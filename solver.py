# Maze solver v10 -- synthesis of legs 9e / X1 / X2 / X3 / X4.
#
# Dispatch order (per maze):
#   1. Transpose gate (9e), then parse the row-major mask o first
#      (translate + int(,2)).  Everything cheap is decided on o.
#   2. Junction masks on o -> contract gate -> contraction route;
#      deque gate -> per-cell deque route.  Neither builds boards.
#   3. Dense gate, arbitrated by segment counts on o: the segment
#      engine (X2) for low-segment full-span shapes (segmin<=200,
#      segmax<=260, clean strips excluded).  The X4 A* engine was
#      benched against segment and checkerboard on the overlap
#      families and dropped as dominated by checkerboard bi.
#   4. Row-major probe (9e mode1, 48 layers from E) for mazes not
#      predicted deep: shallow verdicts resolve here -- answers <=48,
#      sealed pockets, the uniE route.  Shallow mazes never pay
#      checkerboard construction.
#   5. Deep mazes only: build checkerboard boards from the already
#      translated bytes (stride-2 slices, phantom padding for odd C)
#      and run the X1 windowed bidirectional checkerboard engine
#      (BB=32 bi / 16 probe-uni as swept in leg X1).
#
# Ship shape (leg X3): this readable source is compiled under
# Python 3.13 into a marshal blob carried on one line by main.py;
# main.py falls back to an embedded zlib copy of this source on any
# other interpreter version.  All engines are inlined here -- there
# are no lazy exec strings, so no trigger compiles are paid at run
# time under the marshal path.

import sys, os

# bisect is imported lazily on first contract/segment use: a fresh
# import costs 0.4-0.7 ms, which runs that never take those routes
# should not pay.
_bl = None

_TT = bytes.maketrans(b'.SE#\n', b'11100')
_TV = bytes.maketrans(b'.SE#\n', b'\x00\x00\x00\x01\x01')
_MC = {}


# ------------------------------------------------------------------
# Row-major windowed bitboard engine (9e _eng, modes 0/1/2).
# State list X: [lo, hi, f, avail, visD, d, vlo, vhi, ow, pc, pc12]
#   mode 1 = probe (48 layers from the start cell, then verdict data)
#   mode 2 = unidirectional windowed BFS
#   mode 0 = bidirectional (kept for completeness; v10 deep route
#            uses the checkerboard bi engine instead)
# ------------------------------------------------------------------

def _mk(o, R, W, p, MM):
    r = p // W
    lo = max(r - MM, 0)
    hi = min(r + MM + 1, R)
    lw = lo * W
    f = 1 << (p - lw)
    ow = (o >> lw) & ((1 << ((hi - lo) * W)) - 1)
    return [lo, hi, f, ow ^ f, 0, 0, r, r, ow, 1, 0]


def _eng(o, R, C, s, e, mode, MP, A0=None, B0=None):
    W = C + 1
    BB = 12 if mode == 2 else 16
    A = A0 or _mk(o, R, W, s, BB)
    B = B0 or _mk(o, R, W, e, BB)
    RB = range(1, BB + 1)
    RB2 = range(0, BB, 2)
    X, Y = A, B
    ovc = {}
    lo, hi, f, avail, visD, d, vlo, vhi, ow, pc, pc12 = A
    while True:
        if mode == 0:
            if A[9] <= B[9]:
                X, Y = A, B
            else:
                X, Y = B, A
            lo, hi, f, avail, visD, d, vlo, vhi, ow, pc, pc12 = X
        bandlo = lo + ((f & -f).bit_length() - 1) // W
        bandhi = lo + (f.bit_length() - 1) // W
        newlo = bandlo - BB
        if newlo < 0:
            newlo = 0
        newhi = bandhi + BB + 1
        if newhi > R:
            newhi = R
        lw = newlo * W
        if newlo != lo or newhi != hi:
            hw = (newhi - newlo) * W
            M = _MC.get(hw)
            if M is None:
                M = _MC[hw] = (1 << hw) - 1
            kw = (lo - newlo) * W
            if not visD and kw >= 0 and newhi >= hi:
                t = (ow ^ avail) << kw
                ow = (o >> lw) & M
                avail = ow ^ t
                f <<= kw
            else:
                vg = visD | ((ow ^ avail) << (lo * W))
                ow = (o >> lw) & M
                t = (vg >> lw) & M
                avail = ow ^ t
                visD = vg ^ (t << lw)
                f = (f << kw) if kw >= 0 else (f >> -kw)
            lo = newlo
            hi = newhi
        dy = Y[5]
        skip = max(Y[6] - bandhi, bandlo - Y[7], MP - d - dy)
        if skip > BB:
            ovw = 0
        elif mode:
            ovw = 1 << (e - lw)
        else:
            ck = (id(Y), dy)
            vg = ovc.get(ck)
            if vg is None:
                vg = ovc[ck] = Y[4] | ((Y[8] ^ Y[3]) << (Y[0] * W))
            ovw = vg >> lw
        if ovw:
            for i in RB:
                f = (f << 1 | f >> 1 | f << W | f >> W) & avail
                if i >= skip and f & ovw:
                    return d + i + dy, X
                avail ^= f
        else:
            for _ in RB2:
                f = (f << 1 | f >> 1 | f << W | f >> W) & avail
                avail ^= f
                f = (f << 1 | f >> 1 | f << W | f >> W) & avail
                avail ^= f
        if not f:
            return -1, X
        d += BB
        if mode < 2:
            pc = f.bit_count()
            if d == 16:
                X[10] = pc
            if mode == 0 or d >= 48 or (pc > 16 and d <= 24):
                X[:6] = lo, hi, f, avail, visD, d
                X[8] = ow
                X[9] = pc
                if mode == 0:
                    if newlo < vlo:
                        vlo = newlo
                        X[6] = vlo
                    nh1 = newhi - 1
                    if nh1 > vhi:
                        vhi = nh1
                        X[7] = vhi
                else:
                    sr = s // W
                    X[6] = max(sr - d, 0)
                    X[7] = min(sr + d, R - 1)
                    return None, X


# ------------------------------------------------------------------
# Checkerboard engine (leg X1).  Boards are the stride-2 slices of
# the translated block (Wp odd, so string parity == (r+c) parity).
# Each BFS layer alternates boards and costs 8 bigint ops on half
# the limbs of the row-major layout.  Windowed bidirectional form
# mirrors _eng: band +- BB windows, smaller-frontier block choice,
# AND-skip via the Manhattan bound.  BB=32 for bi, 16 otherwise.
# State list: [lo, hi, f, aB, aW, vB, vW, d, vlo, vhi, owB, owW,
#              pc, pc12, obB, obW, fb]
# ------------------------------------------------------------------

def _win(avB, avW, lB, lW, Wp, R, lo, hi):
    ps = (lo * Wp) // 2
    if hi == R and (R & 1):
        peB, peW = lB, lW
    else:
        peB = peW = (hi * Wp) // 2
    obB = lB - peB
    obW = lW - peW
    wbB = peB - ps
    wbW = peW - ps
    MB = _MC.get(wbB)
    if MB is None:
        MB = _MC[wbB] = (1 << wbB) - 1
    MW = _MC.get(wbW)
    if MW is None:
        MW = _MC[wbW] = (1 << wbW) - 1
    return (avB >> obB) & MB, (avW >> obW) & MW, obB, obW, MB, MW


def _mkc(avB, avW, lB, lW, Wp, R, r, bit, b, BB):
    lo = r - BB
    if lo < 0:
        lo = 0
    lo &= ~1
    hi = r + BB + 1
    if hi >= R:
        hi = R
    elif hi & 1:
        hi += 1
    owB, owW, obB, obW, MB, MW = _win(avB, avW, lB, lW, Wp, R, lo, hi)
    f = 1 << (bit - (obB if b == 0 else obW))
    if b == 0:
        aB, aW = owB ^ f, owW
    else:
        aB, aW = owB, owW ^ f
    return [lo, hi, f, aB, aW, 0, 0, 0, r, r, owB, owW, 1, 0, obB, obW, b]


def _engc(avB, avW, lB, lW, Wp, R, sb, sbit, eb, ebit, sr, er, mode, MP, A0=None, B0=None):
    S1 = Wp // 2
    S2 = S1 + 1
    dl = lB - lW
    BB = 32 if mode == 0 else 16
    A = A0 or _mkc(avB, avW, lB, lW, Wp, R, sr, sbit, sb, BB)
    if B0:
        B = B0
    elif mode == 2:
        B = [0] * 17
        B[8] = B[9] = er
    else:
        B = _mkc(avB, avW, lB, lW, Wp, R, er, ebit, eb, BB)
    X, Y = A, B
    ovc = {}
    lo, hi, f, aB, aW, vB, vW, d, vlo, vhi, owB, owW, pc, pc12, obB, obW, fb = A
    while True:
        if mode == 0:
            if A[12] <= B[12]:
                X, Y = A, B
            else:
                X, Y = B, A
            lo, hi, f, aB, aW, vB, vW, d, vlo, vhi, owB, owW, pc, pc12, obB, obW, fb = X
        lb = lB if fb == 0 else lW
        obf = obB if fb == 0 else obW
        pmin = lb - obf - f.bit_length()
        pmax = lb - obf - ((f & -f).bit_length())
        bandlo = (2 * pmin + fb) // Wp
        bandhi = (2 * pmax + fb) // Wp
        newlo = bandlo - BB
        if newlo < 0:
            newlo = 0
        newlo &= ~1
        newhi = bandhi + BB + 1
        if newhi >= R:
            newhi = R
        elif newhi & 1:
            newhi += 1
        if newlo != lo or newhi != hi:
            nowB, nowW, nobB, nobW, MB, MW = _win(avB, avW, lB, lW, Wp, R, newlo, newhi)
            shB = obB - nobB
            shW = obW - nobW
            if not vB and not vW and newhi >= hi and newlo <= lo:
                aB = nowB ^ ((owB ^ aB) << shB)
                aW = nowW ^ ((owW ^ aW) << shW)
            else:
                vgB = vB | ((owB ^ aB) << obB)
                vgW = vW | ((owW ^ aW) << obW)
                tB = (vgB >> nobB) & MB
                tW = (vgW >> nobW) & MW
                aB = nowB ^ tB
                aW = nowW ^ tW
                vB = vgB ^ (tB << nobB)
                vW = vgW ^ (tW << nobW)
            shf = shB if fb == 0 else shW
            f = (f << shf) if shf >= 0 else (f >> -shf)
            owB, owW, obB, obW = nowB, nowW, nobB, nobW
            lo, hi = newlo, newhi
        dy = Y[7]
        skip = max(Y[8] - bandhi, bandlo - Y[9], MP - d - dy)
        if skip > BB:
            ovB = ovW = 0
        elif mode:
            if eb == 0:
                ovB = 1 << (ebit - obB)
                ovW = 0
            else:
                ovB = 0
                ovW = 1 << (ebit - obW)
        else:
            ck = (id(Y), dy, obB, obW)
            ov = ovc.get(ck)
            if ov is None:
                ov = ovc[ck] = ((Y[5] | ((Y[10] ^ Y[3]) << Y[14])) >> obB, (Y[6] | ((Y[11] ^ Y[4]) << Y[15])) >> obW)
            ovB, ovW = ov
        if fb == 0:
            avC, avN = aB, aW
            ovC, ovN = ovB, ovW
        else:
            avC, avN = aW, aB
            ovC, ovN = ovW, ovB
        da = (obB - obW == dl) == (fb == 0)
        if ovB or ovW:
            if da:
                for i in range(1, BB + 1, 2):
                    f = (f | (f << 1) | (f >> S1) | (f << S2)) & avN
                    avN ^= f
                    if i >= skip and f & ovN:
                        return d + i + dy, X
                    f = (f | (f >> 1) | (f << S1) | (f >> S2)) & avC
                    avC ^= f
                    if i + 1 >= skip and f & ovC:
                        return d + i + 1 + dy, X
            else:
                for i in range(1, BB + 1, 2):
                    f = (f | (f >> 1) | (f << S1) | (f >> S2)) & avN
                    avN ^= f
                    if i >= skip and f & ovN:
                        return d + i + dy, X
                    f = (f | (f << 1) | (f >> S1) | (f << S2)) & avC
                    avC ^= f
                    if i + 1 >= skip and f & ovC:
                        return d + i + 1 + dy, X
        else:
            for _ in range(BB // 2):
                if da:
                    f = (f | (f << 1) | (f >> S1) | (f << S2)) & avN
                    avN ^= f
                    f = (f | (f >> 1) | (f << S1) | (f >> S2)) & avC
                    avC ^= f
                else:
                    f = (f | (f >> 1) | (f << S1) | (f >> S2)) & avN
                    avN ^= f
                    f = (f | (f << 1) | (f >> S1) | (f << S2)) & avC
                    avC ^= f
        if fb == 0:
            aB, aW = avC, avN
        else:
            aB, aW = avN, avC
        if not f:
            return -1, X
        d += BB
        if mode < 2:
            pc = f.bit_count()
            if d == 16:
                X[13] = pc
            if mode == 0 or d >= 48 or (pc > 16 and d <= 24):
                if mode == 0:
                    if newlo < vlo:
                        vlo = newlo
                    nh1 = newhi - 1
                    if nh1 > vhi:
                        vhi = nh1
                else:
                    vlo = max(sr - d, 0)
                    vhi = min(sr + d, R - 1)
                X[:] = lo, hi, f, aB, aW, vB, vW, d, vlo, vhi, owB, owW, pc, X[13], obB, obW, fb
                if mode:
                    return None, X


# ------------------------------------------------------------------
# Per-cell deque BFS (9e route for junction-sparse mazes).
# ------------------------------------------------------------------

def _deque(block, R, C, si, ei):
    W = C + 1
    pad = b'\n' * W
    dist = list((pad + block + pad).translate(_TV))
    si = W + si
    ei = W + ei
    dist[si] = 2
    q = [si]
    ap = q.append
    for u in q:
        du = dist[u] + 1
        if u == ei:
            return du - 3
        v = u - 1
        if not dist[v]:
            dist[v] = du
            ap(v)
        v = u + 1
        if not dist[v]:
            dist[v] = du
            ap(v)
        v = u - W
        if not dist[v]:
            dist[v] = du
            ap(v)
        v = u + W
        if not dist[v]:
            dist[v] = du
            ap(v)
    return -1


# ------------------------------------------------------------------
# Contraction route (9e _contract2): junction/turn nodes only,
# weighted edges along straight corridors, bucket Dijkstra.
# A 12-layer bit probe from E first resolves shallow sealed cases.
# ------------------------------------------------------------------

def _contract2(block, R, C, si, ei, oc, M2, o, e):
    global _bl
    if _bl is None:
        from bisect import bisect_left as _bl
    bisect_left = _bl
    f = 1 << e
    avail = o ^ f
    W0 = C + 1
    for _ in range(12):
        f = (f << 1 | f >> 1 | f << W0 | f >> W0) & avail
        if not f:
            return -1
        avail ^= f
    W = C + 1
    tot = len(block)
    ba = bytearray(block)
    mb = memoryview(M2.to_bytes(((tot + 63) >> 6) << 3, 'little')).cast('Q')
    npos = []
    ap = npos.append
    for bi, v in enumerate(mb):
        if v:
            base = tot - 1 - (bi << 6)
            while v:
                lb = v & -v
                bidx = base - lb.bit_length() + 1
                ba[bidx] = 78
                ap(bidx)
                v ^= lb
    npos.reverse()
    N = len(npos)
    adj = [[] for _ in range(N)]
    find = ba.find
    rowend = W
    for i in range(N - 1):
        a = npos[i]
        b = npos[i + 1]
        while b >= rowend:
            rowend += W
        if a >= rowend - W and find(b'#', a + 1, b) < 0:
            w = b - a
            adj[i].append((i + 1, w))
            adj[i + 1].append((i, w))
    tb = b'\n'.join(ba[c::W] for c in range(C))
    Rp1 = R + 1
    tpos = []
    ap = tpos.append
    for i in range(N):
        r, c = divmod(npos[i], W)
        ap((c * Rp1 + r, i))
    tpos.sort()
    find = tb.find
    colend = Rp1
    for i in range(N - 1):
        a, u = tpos[i]
        b, v = tpos[i + 1]
        while b >= colend:
            colend += Rp1
        if a >= colend - Rp1 and find(b'#', a + 1, b) < 0:
            w = b - a
            adj[u].append((v, w))
            adj[v].append((u, w))
    si_id = bisect_left(npos, si)
    ei_id = bisect_left(npos, ei)
    distv = [-1] * N
    distv[si_id] = 0
    buckets = {0: [si_id]}
    active = [0]
    head = 0
    while head < len(active):
        cur = active[head]
        head += 1
        for u in buckets.pop(cur):
            if distv[u] != cur:
                continue
            if u == ei_id:
                return cur
            for v, w in adj[u]:
                nd = cur + w
                dv = distv[v]
                if dv < 0 or nd < dv:
                    distv[v] = nd
                    nb = buckets.get(nd)
                    if nb is None:
                        buckets[nd] = [v]
                        lo = head
                        hi = len(active)
                        while lo < hi:
                            mid = (lo + hi) // 2
                            if active[mid] < nd:
                                lo = mid + 1
                            else:
                                hi = mid
                        active.insert(lo, nd)
                    else:
                        nb.append(v)
    return -1


# ------------------------------------------------------------------
# Segment-graph engine (leg X2, uni circular-bucket Dial over lazy
# portal states).  Exact by the forward-clamp lemma: crossings of
# an optimal path are clamp relaxations created in distance order.
# Orientation (horizontal / vertical segments) follows the segment
# counts computed on o; the vertical case transposes the block.
# ------------------------------------------------------------------

def _seg(o, block, R, C, si, ei, oc, segh, segv):
    global _bl
    if _bl is None:
        from bisect import bisect_left as _bl
    bisect_left = _bl
    W = C + 1
    sr, sc = divmod(si, W)
    er, ec = divmod(ei, W)
    if segv * 5 < segh * 4:
        block = b'\n'.join([block[c::W] for c in range(C)]) + b'\n'
        o = int(block.translate(_TT), 2)
        R, C = C, R
        W = C + 1
        sr, sc, er, ec = sc, sr, ec, er
        segh = segv
    tot = R * W
    if (R * C - oc) > 2 * segh + 2000:
        S = o & ~(o >> 1)
        E = o & ~(o << 1)
        nb = ((tot + 63) >> 6) << 3
        smv = memoryview(S.to_bytes(nb, 'little')).cast('Q')
        emv = memoryview(E.to_bytes(nb, 'little')).cast('Q')
        sidx = []
        ap = sidx.append
        for wi in range(len(smv) - 1, -1, -1):
            w = smv[wi]
            bs = wi << 6
            while w:
                b = w.bit_length() - 1
                ap(tot - 1 - bs - b)
                w ^= 1 << b
        eidx = []
        ap = eidx.append
        for wi in range(len(emv) - 1, -1, -1):
            w = emv[wi]
            bs = wi << 6
            while w:
                b = w.bit_length() - 1
                ap(tot - 1 - bs - b)
                w ^= 1 << b
        nseg = len(sidx)
        L = [0] * nseg
        Rr = [0] * nseg
        counts = [0] * R
        for k in range(nseg):
            r, c = divmod(sidx[k], W)
            L[k] = c
            Rr[k] = eidx[k] - r * W
            counts[r] += 1
        starts = [0]
        for c in counts:
            starts.append(starts[-1] + c)
    else:
        rows = block.split(b'\n')
        L = []
        Rr = []
        starts = [0] * (R + 1)
        apL = L.append
        apR = Rr.append
        for r in range(R):
            pos = 0
            for piece in rows[r].split(b'#'):
                ln = len(piece)
                if ln:
                    apL(pos)
                    apR(pos + ln - 1)
                pos += ln + 1
            starts[r + 1] = len(L)
        nseg = len(L)
    sseg = eseg = -1
    for i in range(starts[sr], starts[sr + 1]):
        if L[i] <= sc <= Rr[i]:
            sseg = i
            break
    for i in range(starts[er], starts[er + 1]):
        if L[i] <= ec <= Rr[i]:
            eseg = i
            break
    NB = [[] for _ in range(nseg)]
    for r in range(R - 1):
        i = starts[r]
        i1 = starts[r + 1]
        j = i1
        j1 = starts[r + 2]
        while i < i1 and j < j1:
            li = L[i]
            ri = Rr[i]
            lj = L[j]
            rj = Rr[j]
            lo = li if li > lj else lj
            hi = ri if ri < rj else rj
            if lo <= hi:
                NB[i].append((j, lo, hi))
                NB[j].append((i, lo, hi))
            if ri < rj:
                i += 1
            else:
                j += 1
    NC = []
    NS = []
    NL = []
    NR = []
    dA = []
    cols = [[] for _ in range(nseg)]
    pd = [{} for _ in range(nseg)]

    def mk(s, c):
        v = len(NC)
        NC.append(c)
        NS.append(s)
        NL.append(-1)
        NR.append(-1)
        dA.append(-1)
        cs = cols[s]
        k = bisect_left(cs, c)
        cs.insert(k, c)
        pd[s][c] = v
        if k > 0:
            u = pd[s][cs[k - 1]]
            NL[v] = u
            NR[u] = v
        if k + 1 < len(cs):
            u = pd[s][cs[k + 1]]
            NR[v] = u
            NL[u] = v
        return v

    src = mk(sseg, sc)
    tgt = mk(eseg, ec)
    if src == tgt:
        return 0
    dA[src] = 0
    bk = [[] for _ in range(128)]
    bk[0].append(src)
    alive = 1
    cur = 0
    while alive:
        b = bk[cur & 127]
        while b:
            u = b.pop()
            alive -= 1
            if dA[u] != cur:
                continue
            if u == tgt:
                return cur
            s = NS[u]
            c = NC[u]
            v = NL[u]
            if v >= 0:
                nd = cur + c - NC[v]
                if dA[v] < 0 or nd < dA[v]:
                    dA[v] = nd
                    bk[nd & 127].append(v)
                    alive += 1
            v = NR[u]
            if v >= 0:
                nd = cur + NC[v] - c
                if dA[v] < 0 or nd < dA[v]:
                    dA[v] = nd
                    bk[nd & 127].append(v)
                    alive += 1
            for t, lo, hi in NB[s]:
                x = lo if c < lo else hi if c > hi else c
                nd = cur + (x - c if x > c else c - x) + 1
                try:
                    v = pd[t][x]
                except KeyError:
                    v = mk(t, x)
                    dA[v] = nd
                    bk[nd & 127].append(v)
                    alive += 1
                else:
                    if dA[v] < 0 or nd < dA[v]:
                        dA[v] = nd
                        bk[nd & 127].append(v)
                        alive += 1
        cur += 1
    return -1


# ------------------------------------------------------------------
# Dispatch.
# ------------------------------------------------------------------

def _boards(t, R, C, W, si, ei):
    # Checkerboard boards from the translated bytes t (already paid
    # for by the row-major parse): stride-2 slices, int per board.
    # Odd C gets one phantom '0' column per row so Wp stays odd.
    if C & 1:
        Wp = C + 2
        u = b'0'.join([t[i:i + W] for i in range(0, R * W, W)]) + b'0'
        sp = si + si // W
        ep = ei + ei // W
    else:
        Wp = W
        u = t
        sp = si
        ep = ei
    sB = u[0::2]
    sW = u[1::2]
    avB = int(sB, 2)
    avW = int(sW, 2)
    lB = len(sB)
    lW = len(sW)
    sb = sp & 1
    eb = ep & 1
    sbit = (lB - 1 - sp // 2) if sb == 0 else (lW - 1 - sp // 2)
    ebit = (lB - 1 - ep // 2) if eb == 0 else (lW - 1 - ep // 2)
    return avB, avW, lB, lW, Wp, sb, sbit, eb, ebit


def solve(block, R, C):
    si = block.find(b'S')
    ei = block.find(b'E')
    W = C + 1
    n = R * C
    sr, sc = divmod(si, W)
    er, ec = divmod(ei, W)
    dr = abs(sr - er)
    dc = abs(sc - ec)
    manh = dr + dc
    if manh == 1:
        return 1
    # 1. Transpose gate (9e), then parse the row-major mask first.
    if C * 3 > R * 4 and manh >= 60 and n > 2500 and dc > dr:
        wc = block.count(35)
        w100 = wc * 100
        if wc * 2 <= n and (n >= 10000 or w100 > n * 47 or w100 <= n * 40):
            block = b'\n'.join([block[c::W] for c in range(C)]) + b'\n'
            si, ei = sc * (R + 1) + sr, ec * (R + 1) + er
            R, C = C, R
            W = C + 1
            dr, dc = dc, dr
            sr, sc, er, ec = sc, sr, ec, er
    tot = R * W
    if len(block) < tot:
        # Defensive pad for a truncated final row (well-formed input
        # never triggers this): missing cells read as walls.
        block = block.ljust(tot, b'\n')
    s = tot - 1 - si
    e = tot - 1 - ei
    t = block.translate(_TT)
    o = int(t, 2)
    oc = o.bit_count()
    # 2. Junction masks -> contract route, then deque route.
    if manh > 36 and oc * 3 < n * 2 and oc * 100 < n * 53:
        hasL = o & (o << 1)
        hasR = o & (o >> 1)
        hasU = o & (o << W)
        hasD = o & (o >> W)
        hlr = hasL & hasR
        hud = hasU & hasD
        a3 = (hlr & (hasU | hasD)) | (hud & (hasL | hasR))
        jc = a3.bit_count()
        if jc <= 448 and oc >= 1500:
            hs = hlr | hud
            deg2m = (hs | ((hasL | hasR) & (hasU | hasD))) & ~a3
            straight = deg2m & hs
            M2 = a3 | (deg2m ^ straight) | (1 << s) | (1 << e)
            N2 = M2.bit_count()
            if N2 <= 450 and oc >= 6 * N2 and straight.bit_count() >= 12 * N2:
                return _contract2(block, R, C, si, ei, oc, M2, o, e)
        if jc * 12 < oc or (jc * 4 > oc and hasR.bit_count() + hasD.bit_count() - oc <= 7):
            if manh > 48 and oc >= 1500 and jc * 18 >= oc:
                avB, avW, lB, lW, Wp, sb, sbit, eb, ebit = _boards(t, R, C, W, si, ei)
                return _engc(avB, avW, lB, lW, Wp, R, sb, sbit, eb, ebit, sr, er, 0 if jc * 14 >= oc else 2, manh)[0]
            return _deque(block, R, C, si, ei)
    # 3. Dense gate: the segment engine.  Segment counts on o (~5 us)
    #    arbitrate segment vs checkerboard; both engines and the X4
    #    A* engine were benched interleaved on the overlap families
    #    (open-mid-edge / open-mid-mid / wall-detour / open / sealed /
    #    open-dr10 / hwall-detour).  A* lost to checkerboard bi on
    #    every family (open-mid-edge 271 vs 246 us, open-mid-mid 247
    #    vs 188, open-dr10 370 vs 271; its detour shapes abort), so
    #    the A* engine is dropped as dominated.  The segment engine
    #    wins the diagonal/sealed/detour full-span shapes (open 316
    #    vs 417, wall-detour 471 vs 591, sealed-mid 297 vs 397) but
    #    loses clean strips to checkerboard (open-mid-edge 329 vs
    #    246), loses rooms (segmax 358), and loses narrow
    #    post-transpose shapes to the row-major engine (wide-sealed
    #    40x120: segment 156 vs 9e 119 us), hence the n>=10000
    #    bound; the gate below encodes exactly those bounds.  No
    #    probe precedes the segment route: manh>=96 rules out
    #    answers <=48, and the Dial search bounds sealed pockets
    #    by the segment count.
    if n >= 2500 and manh >= 96 and oc * 20 >= n * 17:
        segh = oc - (o & (o >> 1)).bit_count()
        segv = oc - (o & (o >> W)).bit_count()
        segmin = segh if segh < segv else segv
        segmax = segv if segh < segv else segh
        if n >= 10000 and segmin <= 200 and segmax <= 260 and (manh >= 170 or dr >= R - 3 or dc >= C - 3) and not (dc >= C - 3 and dr <= 30 and segh <= 140) and not (dr >= R - 3 and dc <= 30 and segv <= 140):
            return _seg(o, block, R, C, si, ei, oc, segh, segv)
    # 4. Shallow verdicts.  The checkerboard engine's saving scales
    #    with layers x limbs, while its overhead (boards + probe
    #    adjusts, ~40 us) is fixed; per-maze p1 benches split
    #    cleanly: mid mazes (manh<100 and n<10000) and narrow
    #    post-transpose mazes (W<60, where row-major limbs are
    #    already small) are won by the 9e row-major dispatch
    #    (edge-uni, probe, uniE verdict, bi reusing the probe
    #    state), so they run it verbatim -- shallow mazes there
    #    never pay board construction.  Remaining mazes predicted
    #    deep (manh>=100, oc>=60%) skip probing: checkerboard bi
    #    fresh dominates there (rand15/30, braided, open-mid-mid).
    #    All other large mazes (oc<60%, or manh<100 with n>=10000)
    #    run the windowed 48-layer probe first: it resolves
    #    answers <=48 and pockets dying within 48 layers without
    #    board construction (the rand45 shallow fix -- pockets
    #    dying at layers 17-48 must not pay for boards), its uniE
    #    verdict continues row-major (wins on long thin corridors:
    #    p1 maze20 ans455, uniE ~352 us vs cb-bi ~546 us), and
    #    only unresolved mazes fall through to the boards.  Fat
    #    surviving frontiers go to checkerboard bi (the 9e uniS
    #    continuation is dominated there: braided +55%, rand50
    #    +34%); thin frontiers split by trend (shrinking -> bi
    #    reuse, growing -> uniS), as benched on rand45 survivors.
    if n <= 2500:
        return _eng(o, R, C, s, e, 2, manh)[0]
    if W < 60 or (manh < 100 and n < 10000):
        if manh >= 100 and oc * 10 >= n * 9 and (dr >= R - 3 or dc >= C - 3):
            return _eng(o, R, C, s, e, 2, manh)[0]
        r, X = _eng(o, R, C, e, s, 1, manh)
        if r is not None:
            return r
        if X[5] == 48 and X[10] <= 2 and X[9] <= 16 and (X[9] <= 2 or n >= 10000):
            return _eng(o, R, C, e, s, 2, manh, X)[0]
        return _eng(o, R, C, s, e, 0, manh, None, X)[0]
    if manh < 100 or oc * 10 < n * 6:
        r, X = _eng(o, R, C, e, s, 1, manh)
        if r is not None:
            return r
        if X[5] == 48 and X[10] <= 2 and X[9] <= 16 and (X[9] <= 2 or n >= 10000):
            return _eng(o, R, C, e, s, 2, manh, X)[0]
        if X[9] <= 20 and X[9] < X[10]:
            # Thin shrinking frontier (rand45 pockets dying past 48
            # layers): row-major bi reusing the probe state beats
            # paying board construction for a fresh checkerboard
            # search (benched: 8-22 us vs 53-58 us continuations).
            return _eng(o, R, C, s, e, 0, manh, None, X)[0]
        if X[9] <= 20 and X[10] >= 3 and n >= 10000 and oc * 10 < n * 6:
            # Thin growing frontier: the 9e uniS continuation beats
            # bi reuse (rand45 survivor: 159 vs 272 us).
            return _eng(o, R, C, s, e, 2, manh)[0]
    # 5. Deep mazes: checkerboard boards from the translated bytes
    #    already in hand (single translate, stride slices, int per
    #    board; odd C gets one phantom '0' column per row so the
    #    row stride Wp stays odd), then the X1 bi engine.
    avB, avW, lB, lW, Wp, sb, sbit, eb, ebit = _boards(t, R, C, W, si, ei)
    return _engc(avB, avW, lB, lW, Wp, R, sb, sbit, eb, ebit, sr, er, 0, manh)[0]


def main():
    a = sys.argv
    inp, outp = a[1:3] if len(a) > 2 else ('/input/' + (n := os.listdir('/input')[0]), '/output/' + n[:-3] + '.out')
    data = open(inp, 'rb').read()
    out = []
    ap = out.append
    find = data.find
    T = int(data[:(pos := find(b'\n'))])
    pos += 1
    for _ in range(T):
        nl = find(b'\n', pos)
        R, C = map(int, data[pos:nl].split())
        pos = nl + 1
        ln = R * (C + 1)
        ap(str(solve(data[pos:pos + ln], R, C)))
        pos += ln
    open(outp, 'w').write('\n'.join(out) + '\n')


if __name__ == '__main__':
    main()
