import sys
import os
from heapq import heappush, heappop

# Translate table: '#' -> '0', everything else -> '1' (open cell).
_T01 = bytes(48 if i == 35 else 49 for i in range(256))


def _mask(grid, R, C):
    """Open-cell mask, stride W=C+1, mirrored layout: bit
    p(r,c) = (R-1-r)*W + (C-c) set iff cell (r,c) is open.
    Column 0 of each stride row is a guard bit (always 0), so the
    dilation ((f<<1)|(f>>1)|(f<<W)|(f>>W)) & avail never wraps."""
    T = grid.translate(_T01)
    mv = memoryview(T)
    J = b'0'.join([mv[r * C:(r + 1) * C] for r in range(R)]) + b'0'
    return int(J, 2)


def _e_probe(o, R, C, e, cap):
    """Windowed death probe: True if E's component dies within cap rounds."""
    W = C + 1
    er = e // W
    lo = er - 8
    if lo < 0: lo = 0
    hi = er + 9
    if hi > R: hi = R
    wm = (1 << ((hi - lo) * W)) - 1
    ow = (o >> (lo * W)) & wm
    f = 1 << (e - lo * W)
    avail = ow ^ f
    frlo = frhi = er
    for _ in range(cap):
        if frlo == lo and lo > 0:
            k = 16 if lo >= 16 else lo
            lo -= k
            f <<= k * W
            avail <<= k * W
            avail |= (o >> (lo * W)) & ((1 << (k * W)) - 1)
        if frhi == hi - 1 and hi < R:
            oldhi = hi
            hi += 16
            if hi > R: hi = R
            avail |= ((o >> (oldhi * W)) & ((1 << ((hi - oldhi) * W)) - 1)) << ((oldhi - lo) * W)
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
        if not f:
            return True
        avail ^= f
        if frlo > lo: frlo -= 1
        if frhi < hi - 1: frhi += 1
    return False


def _bit_bfs(o, R, C, s, e, cap):
    """Block-windowed bit-parallel BFS from s (16-round blocks, margin 18).
    Returns distance or -1, or None if rounds exceed cap (caller falls
    back to deque BFS). visD records visited bits in rows dropped from
    the window so re-extension never resurrects visited cells."""
    W = C + 1
    margin = 18
    sr = s // W
    lo = sr - margin
    if lo < 0: lo = 0
    hi = sr + margin + 1
    if hi > R: hi = R
    wm = (1 << ((hi - lo) * W)) - 1
    ow = (o >> (lo * W)) & wm
    f = 1 << (s - lo * W)
    avail = ow ^ f
    visD = 0
    d = 0
    while True:
        rmin = ((f & -f).bit_length() - 1) // W
        rmax = (f.bit_length() - 1) // W
        bandlo = lo + rmin
        bandhi = lo + rmax
        newlo = bandlo - margin
        if newlo < 0: newlo = 0
        newhi = bandhi + margin + 1
        if newhi > R: newhi = R
        if newlo > lo:
            k = newlo - lo
            m = (1 << (k * W)) - 1
            visD |= (((o >> (lo * W)) & m) ^ (avail & m)) << (lo * W)
            f >>= k * W
            avail >>= k * W
            lo = newlo
        if newhi < hi:
            m = (1 << ((hi - newhi) * W)) - 1
            sh = (newhi - lo) * W
            visD |= (((o >> (newhi * W)) & m) ^ ((avail >> sh) & m)) << (newhi * W)
            hi = newhi
            avail &= (1 << ((hi - lo) * W)) - 1
        if newlo < lo:
            k = lo - newlo
            f <<= k * W
            avail <<= k * W
            m = (1 << (k * W)) - 1
            avail |= ((o >> (newlo * W)) & m) & ~((visD >> (newlo * W)) & m)
            lo = newlo
        if newhi > hi:
            m = (1 << ((newhi - hi) * W)) - 1
            avail |= (((o >> (hi * W)) & m) & ~((visD >> (hi * W)) & m)) << ((hi - lo) * W)
            hi = newhi
        ebit = (1 << (e - lo * W)) if lo * W <= e < hi * W else 0
        d0 = d
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
        if f & ebit: return d0 + 1
        if not f: return -1
        avail ^= f
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
        if f & ebit: return d0 + 2
        if not f: return -1
        avail ^= f
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
        if f & ebit: return d0 + 3
        if not f: return -1
        avail ^= f
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
        if f & ebit: return d0 + 4
        if not f: return -1
        avail ^= f
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
        if f & ebit: return d0 + 5
        if not f: return -1
        avail ^= f
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
        if f & ebit: return d0 + 6
        if not f: return -1
        avail ^= f
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
        if f & ebit: return d0 + 7
        if not f: return -1
        avail ^= f
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
        if f & ebit: return d0 + 8
        if not f: return -1
        avail ^= f
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
        if f & ebit: return d0 + 9
        if not f: return -1
        avail ^= f
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
        if f & ebit: return d0 + 10
        if not f: return -1
        avail ^= f
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
        if f & ebit: return d0 + 11
        if not f: return -1
        avail ^= f
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
        if f & ebit: return d0 + 12
        if not f: return -1
        avail ^= f
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
        if f & ebit: return d0 + 13
        if not f: return -1
        avail ^= f
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
        if f & ebit: return d0 + 14
        if not f: return -1
        avail ^= f
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
        if f & ebit: return d0 + 15
        if not f: return -1
        avail ^= f
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
        if f & ebit: return d0 + 16
        if not f: return -1
        avail ^= f
        d = d0 + 16
        if d >= cap:
            return None


def _bidir_bit(o, R, C, s, e, margin=28, block=26):
    W = C + 1
    masks = {}

    def M(bits):
        m = masks.get(bits)
        if m is None:
            m = (1 << bits) - 1
            masks[bits] = m
        return m

    def init(x):
        xr = x // W
        lo = xr - margin
        if lo < 0: lo = 0
        hi = xr + margin + 1
        if hi > R: hi = R
        ow = (o >> (lo * W)) & M((hi - lo) * W)
        f = 1 << (x - lo * W)
        return [lo, hi, f, ow ^ f, 0, xr, xr]  # lo, hi, f, avail, visD, vlo, vhi

    def adjust(sd):
        """Returns True if window or visited-range changed."""
        lo, hi, f, avail, visD, vlo, vhi = sd
        rmin = ((f & -f).bit_length() - 1) // W
        rmax = (f.bit_length() - 1) // W
        bandlo = lo + rmin
        bandhi = lo + rmax
        changed = False
        if bandlo < vlo:
            vlo = bandlo
            changed = True
        if bandhi > vhi:
            vhi = bandhi
            changed = True
        newlo = bandlo - margin
        if newlo < 0: newlo = 0
        newhi = bandhi + margin + 1
        if newhi > R: newhi = R
        if newlo == lo and newhi == hi:
            sd[5] = vlo
            sd[6] = vhi
            return changed
        if newlo > lo:
            k = newlo - lo
            m = M(k * W)
            visD |= (((o >> (lo * W)) & m) ^ (avail & m)) << (lo * W)
            f >>= k * W
            avail >>= k * W
            lo = newlo
        if newhi < hi:
            m = M((hi - newhi) * W)
            sh = (newhi - lo) * W
            visD |= (((o >> (newhi * W)) & m) ^ ((avail >> sh) & m)) << (newhi * W)
            avail &= M((newhi - lo) * W)
            hi = newhi
        if newlo < lo:
            k = lo - newlo
            f <<= k * W
            avail <<= k * W
            m = M(k * W)
            avail |= ((o >> (newlo * W)) & m) & ~((visD >> (newlo * W)) & m)
            lo = newlo
        if newhi > hi:
            m = M((newhi - hi) * W)
            avail |= (((o >> (hi * W)) & m) & ~((visD >> (hi * W)) & m)) << ((hi - lo) * W)
            hi = newhi
        sd[0] = lo
        sd[1] = hi
        sd[2] = f
        sd[3] = avail
        sd[4] = visD
        sd[5] = vlo
        sd[6] = vhi
        return True

    def cache(a, b):
        """Meeting cache for a expanding vs b.visited: [lo_abs, sh_a, m, vb] or None."""
        lo = a[0] if a[0] > b[5] - block else b[5] - block
        hi = a[1] - 1 if a[1] - 1 < b[6] + block else b[6] + block
        if lo > hi:
            return None
        rows = hi - lo + 1
        m = M(rows * W)
        vb = (b[4] >> (lo * W)) & m
        olo = lo if lo > b[0] else b[0]
        ohi = hi if hi < b[1] - 1 else b[1] - 1
        if olo <= ohi:
            mm = M((ohi - olo + 1) * W)
            ow = (o >> (olo * W)) & mm
            av = (b[3] >> ((olo - b[0]) * W)) & mm
            vb |= (ow ^ av) << ((olo - lo) * W)
        return [lo, (lo - a[0]) * W, m, vb]

    A = init(s)
    B = init(e)
    ca = cache(A, B)
    cb = cache(B, A)
    da = 0
    db = 0
    since_a = 0
    since_b = 0
    while True:
        # --- expand A ---
        f = A[2]
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & A[3]
        da += 1
        if not f:
            return -1
        A[2] = f
        A[3] ^= f
        if ca is not None and (f >> ca[1]) & ca[2] & ca[3]:
            return da + db
        if cb is not None:
            dsh = (cb[0] - A[0]) * W
            if dsh >= 0:
                cb[3] |= (f >> dsh) & cb[2]
            else:
                cb[3] |= (f << -dsh) & cb[2]
        since_a += 1
        if since_a >= block:
            since_a = 0
            if adjust(A):
                ca = cache(A, B)
                cb = cache(B, A)
        # --- expand B ---
        f = B[2]
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & B[3]
        db += 1
        if not f:
            return -1
        B[2] = f
        B[3] ^= f
        if cb is not None and (f >> cb[1]) & cb[2] & cb[3]:
            return da + db
        if ca is not None:
            dsh = (ca[0] - B[0]) * W
            if dsh >= 0:
                ca[3] |= (f >> dsh) & ca[2]
            else:
                ca[3] |= (f << -dsh) & ca[2]
        since_b += 1
        if since_b >= block:
            since_b = 0
            if adjust(B):
                ca = cache(A, B)
                cb = cache(B, A)


_VIS = bytes(1 if i == 35 else 0 for i in range(256))


def _deque_level(grid, R, C, s, e):
    W = C + 2
    pg = bytearray(b'#' * (W * (R + 2)))
    for r in range(R):
        a0 = (r + 1) * W + 1
        pg[a0:a0 + C] = grid[r * C:(r + 1) * C]
    vis = bytearray(bytes(pg).translate(_VIS))
    sr, sc = divmod(s, C)
    er, ec = divmod(e, C)
    si = (sr + 1) * W + sc + 1
    ei = (er + 1) * W + ec + 1
    vis[si] = 1
    frontier = [si]
    nxt = []
    d = 0
    while frontier:
        d += 1
        ap = nxt.append
        for u in frontier:
            v = u - 1
            if not vis[v]:
                if v == ei:
                    return d
                vis[v] = 1
                ap(v)
            v = u + 1
            if not vis[v]:
                if v == ei:
                    return d
                vis[v] = 1
                ap(v)
            v = u - W
            if not vis[v]:
                if v == ei:
                    return d
                vis[v] = 1
                ap(v)
            v = u + W
            if not vis[v]:
                if v == ei:
                    return d
                vis[v] = 1
                ap(v)
        frontier, nxt = nxt, frontier
        nxt.clear()
    return -1


def _contract(grid, R, C, s, e):
    W = C + 2
    H = R + 2
    pg = bytearray(b'#' * (W * H))
    for r in range(R):
        a0 = (r + 1) * W + 1
        pg[a0:a0 + C] = grid[r * C:(r + 1) * C]
    sr, sc = divmod(s, C)
    er, ec = divmod(e, C)
    si = (sr + 1) * W + sc + 1
    ei = (er + 1) * W + ec + 1
    o = int(bytes(pg).translate(_T01)[::-1], 2)
    # neighbor-open masks: bit i set if cell i open and neighbor open
    nL = o & (o >> 1)   # neighbor i-1 open? bit i of o>>1 is open(i+1)... careful below
    # define: hasL[i] = open(i-1): (o << 1) has bit i = open(i-1)
    hasL = o & (o << 1)
    hasR = o & (o >> 1)
    hasU = o & (o << W)
    hasD = o & (o >> W)
    a2 = (hasL & hasR) | (hasL & hasU) | (hasL & hasD) | (hasR & hasU) | (hasR & hasD) | (hasU & hasD)
    a3 = (hasL & hasR & (hasU | hasD)) | (hasU & hasD & (hasL | hasR))
    deg2 = a2 & ~a3
    nodes_mask = (o & ~deg2) | (1 << si) | (1 << ei)
    n = W * H
    node_mark = bytearray(n)
    node_id = {}
    nodes = []
    m = nodes_mask
    while m:
        b = m & -m
        idx = b.bit_length() - 1
        node_id[idx] = len(nodes)
        nodes.append(idx)
        node_mark[idx] = 1
        m ^= b
    adj = [[] for _ in nodes]
    walked = bytearray(n)
    for ui, u in enumerate(nodes):
        for v in (u - 1, u + 1, u - W, u + W):
            if pg[v] == 35:
                continue
            if node_mark[v]:
                vi = node_id[v]
                if vi > ui:
                    adj[ui].append((vi, 1))
                    adj[vi].append((ui, 1))
                continue
            if walked[v]:
                continue
            prev = u
            cur = v
            length = 1
            walked[cur] = 1
            while not node_mark[cur]:
                # degree-2 cell: exactly one open neighbor != prev
                w = cur - 1
                if w != prev and pg[w] != 35:
                    prev, cur = cur, w
                else:
                    w = cur + 1
                    if w != prev and pg[w] != 35:
                        prev, cur = cur, w
                    else:
                        w = cur - W
                        if w != prev and pg[w] != 35:
                            prev, cur = cur, w
                        else:
                            prev, cur = cur, cur + W
                length += 1
                if not node_mark[cur]:
                    walked[cur] = 1
            vi = node_id[cur]
            adj[ui].append((vi, length))
            adj[vi].append((ui, length))
    si_id = node_id[si]
    ei_id = node_id[ei]
    dist = [-1] * len(nodes)
    dist[si_id] = 0
    pq = [(0, si_id)]
    while pq:
        d, u = heappop(pq)
        if d != dist[u]:
            continue
        if u == ei_id:
            return d
        for v, w in adj[u]:
            nd = d + w
            if dist[v] < 0 or nd < dist[v]:
                dist[v] = nd
                heappush(pq, (nd, v))
    return -1



def solve_maze(grid, R, C):
    """grid: bytes of length R*C over {'.', '#', 'S', 'E'}.
    Returns min 4-directional steps S->E, or -1."""
    s0 = grid.find(b'S')
    e0 = grid.find(b'E')
    if s0 < 0 or e0 < 0:
        return -1
    if s0 == e0:
        return 0
    W = C + 1
    o = _mask(grid, R, C)
    sr, sc = divmod(s0, C)
    er, ec = divmod(e0, C)
    s = (R - 1 - sr) * W + (C - sc)
    e = (R - 1 - er) * W + (C - ec)
    n = R * C
    oc = o.bit_count()
    if n <= 1500:
        r = _bit_bfs(o, R, C, s, e, oc + 64)
        return r if r is not None else _deque_level(grid, R, C, s0, e0)
    # Dispatch features via bit-parallel degree counts.
    hasL = o & (o << 1)
    hasR = o & (o >> 1)
    hasU = o & (o << W)
    hasD = o & (o >> W)
    jc = ((hasL & hasR & (hasU | hasD)) | (hasU & hasD & (hasL | hasR))).bit_count()
    if jc <= 30:
        return _contract(grid, R, C, s0, e0)
    if jc * 1000 < oc * 55:
        # Corridor zone: bit BFS wins when the answer is short (setup-bound);
        # race it with a 48-round cap when S/E are close, else deque BFS.
        if abs(sr - er) + abs(sc - ec) < 60:
            r = _bit_bfs(o, R, C, s, e, 48)
            if r is not None:
                return r
        return _deque_level(grid, R, C, s0, e0)
    deg4 = (hasL & hasR & hasU & hasD).bit_count()
    if deg4 * 100 >= oc * 92 and jc * 1000 >= oc * 997:
        # Open field: E may be enclosed; cheap death probe first, else
        # bidirectional bit BFS (its E-side frontier dies on its own).
        if abs(sr - er) + abs(sc - ec) > 24 and _e_probe(o, R, C, e, 32):
            return -1
        return _bidir_bit(o, R, C, s, e)
    if jc * 10 > oc * 9 and deg4 * 20 < oc:
        return _deque_level(grid, R, C, s0, e0)
    if abs(sr - er) + abs(sc - ec) > 24 and _e_probe(o, R, C, e, 32):
        return -1
    r = _bit_bfs(o, R, C, s, e, oc // 3 + 128)
    return r if r is not None else _deque_level(grid, R, C, s0, e0)


def main():
    if len(sys.argv) > 2:
        inp = sys.argv[1]
        outp = sys.argv[2]
    else:
        names = os.listdir('/input')
        name = names[0]
        inp = '/input/' + name
        outp = '/output/' + name[:-3] + '.out'
    with open(inp, 'rb') as fh:
        data = fh.read()
    toks = data.split()
    out = []
    ap = out.append
    sm = solve_maze
    if toks:
        T = int(toks[0])
        i = 1
        for _ in range(T):
            R = int(toks[i])
            C = int(toks[i + 1])
            i += 2
            grid = b''.join(toks[i:i + R])
            i += R
            ap(str(sm(grid, R, C)))
    with open(outp, 'w') as fh:
        fh.write('\n'.join(out) + ('\n' if out else ''))


if __name__ == '__main__':
    main()
