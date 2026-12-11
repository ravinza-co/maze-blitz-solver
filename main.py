import sys, os

_TT = bytes.maketrans(b'.SE#\n', b'11100')
_MC = {}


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
            ovw = (Y[4] | ((Y[8] ^ Y[3]) << (Y[0] * W))) >> lw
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


_DQ_SRC = '''
_TV = bytes.maketrans(b'.SE#\\n', b'\\x00\\x00\\x00\\x01\\x01')
def _deque(block, R, C, si, ei):
    W = C + 1
    pad = b'\\n' * W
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
'''

_deque = _contract2 = None


_C2_SRC = '''
from bisect import bisect_left
def _contract2(block, R, C, si, ei, oc, M2, o, e):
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
    tb = b'\\n'.join(ba[c::W] for c in range(C))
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
'''


def solve(block, R, C):
    global _deque, _contract2
    si = block.find(b'S')
    ei = block.find(b'E')
    W = C + 1
    n = R * C
    sr, sc = divmod(si, W)
    er, ec = divmod(ei, W)
    dr = abs(sr - er)
    dc = abs(sc - ec)
    manh = dr + dc
    if C * 3 > R * 4 and manh >= 60 and n > 2500 and dc > dr:
        wc = block.count(35)
        w100 = wc * 100
        if wc * 2 <= n and (n >= 10000 or w100 > n * 47 or w100 <= n * 40):
            block = b'\n'.join([block[c::W] for c in range(C)]) + b'\n'
            si, ei = sc * (R + 1) + sr, ec * (R + 1) + er
            R, C = C, R
            W = C + 1
            dr, dc = dc, dr
    tot = R * W
    s = tot - 1 - si
    e = tot - 1 - ei
    o = int(block.translate(_TT), 2)
    oc = o.bit_count()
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
                if _contract2 is None:
                    exec(_C2_SRC, globals())
                return _contract2(block, R, C, si, ei, oc, M2, o, e)
        if jc * 12 < oc or (jc * 4 > oc and hasR.bit_count() + hasD.bit_count() - oc <= 7):
            if _deque is None:
                exec(_DQ_SRC, globals())
            return _deque(block, R, C, si, ei)
    if n <= 2500 or (manh >= 100 and oc * 10 >= n * 9 and (dr >= R - 3 or dc >= C - 3)):
        return _eng(o, R, C, s, e, 2, manh)[0]
    r, X = _eng(o, R, C, e, s, 1, manh)
    if r is not None:
        return r
    if X[5] == 48 and X[10] <= 2 and X[9] <= 16 and (X[9] <= 2 or n >= 10000):
        return _eng(o, R, C, e, s, 2, manh, X)[0]
    if X[10] >= 3 and n >= 10000 and oc * 10 < n * 6:
        return _eng(o, R, C, s, e, 2, manh)[0]
    return _eng(o, R, C, s, e, 0, manh, None, X)[0]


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
