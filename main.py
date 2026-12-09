import sys
import os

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
    """Block-windowed bit-parallel BFS from s (24-round blocks, margin 26).
    Returns distance or -1, or None if rounds exceed cap (caller falls
    back to deque BFS). The window tracks the frontier band; visD records
    visited bits in rows dropped from the window so re-extension never
    resurrects visited cells."""
    W = C + 1
    sr = s // W
    er = e // W
    lo = sr - 26
    if lo < 0: lo = 0
    hi = sr + 27
    if hi > R: hi = R
    wm = (1 << ((hi - lo) * W)) - 1
    ow = (o >> (lo * W)) & wm
    f = 1 << (s - lo * W)
    avail = ow ^ f
    visD = 0
    d = 0
    M8 = (1 << (8 * W)) - 1
    while True:
        if d + 24 > cap:
            while True:
                d += 1
                if d > cap: return None
                f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
                if not f: return -1
                if lo * W <= e < hi * W and (f >> (e - lo * W)) & 1:
                    return d
                avail ^= f
                rmin = ((f & -f).bit_length() - 1) // W
                rmax = (f.bit_length() - 1) // W
                if rmin == 0 and lo > 0:
                    k = 8 if lo >= 8 else lo
                    lo -= k
                    f <<= k * W; avail <<= k * W
                    m = M8 if k == 8 else (1 << (k * W)) - 1
                    avail |= ((o >> (lo * W)) & m) & ~((visD >> (lo * W)) & m)
                if rmax == hi - lo - 1 and hi < R:
                    oldhi = hi
                    hi += 8
                    if hi > R: hi = R
                    kk = hi - oldhi
                    m = M8 if kk == 8 else (1 << (kk * W)) - 1
                    avail |= (((o >> (oldhi * W)) & m) & ~((visD >> (oldhi * W)) & m)) << ((oldhi - lo) * W)
        rmin = ((f & -f).bit_length() - 1) // W
        rmax = (f.bit_length() - 1) // W
        bandlo = lo + rmin
        bandhi = lo + rmax
        newlo = bandlo - 26
        if newlo < 0: newlo = 0
        newhi = bandhi + 27
        if newhi > R: newhi = R
        if newlo > lo:
            k = newlo - lo
            m = (1 << (k * W)) - 1
            visD |= (((o >> (lo * W)) & m) ^ (avail & m)) << (lo * W)
            f >>= k * W; avail >>= k * W
            lo = newlo
        if newhi < hi:
            m = (1 << ((hi - newhi) * W)) - 1
            sh = (newhi - lo) * W
            visD |= (((o >> (newhi * W)) & m) ^ ((avail >> sh) & m)) << (newhi * W)
            hi = newhi
            avail &= (1 << ((hi - lo) * W)) - 1
        if newlo < lo:
            k = lo - newlo
            f <<= k * W; avail <<= k * W
            m = (1 << (k * W)) - 1
            avail |= ((o >> (newlo * W)) & m) & ~((visD >> (newlo * W)) & m)
            lo = newlo
        if newhi > hi:
            m = (1 << ((newhi - hi) * W)) - 1
            avail |= (((o >> (hi * W)) & m) & ~((visD >> (hi * W)) & m)) << ((hi - lo) * W)
            hi = newhi
        if bandlo - 24 <= er <= bandhi + 24:
            ebit = (1 << (e - lo * W)) if lo * W <= e < hi * W else 0
        else:
            ebit = 0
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
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
        if f & ebit: return d0 + 17
        if not f: return -1
        avail ^= f
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
        if f & ebit: return d0 + 18
        if not f: return -1
        avail ^= f
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
        if f & ebit: return d0 + 19
        if not f: return -1
        avail ^= f
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
        if f & ebit: return d0 + 20
        if not f: return -1
        avail ^= f
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
        if f & ebit: return d0 + 21
        if not f: return -1
        avail ^= f
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
        if f & ebit: return d0 + 22
        if not f: return -1
        avail ^= f
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
        if f & ebit: return d0 + 23
        if not f: return -1
        avail ^= f
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
        if f & ebit: return d0 + 24
        if not f: return -1
        avail ^= f
        d = d0 + 24


def _deque_bfs(grid, R, C, s, e):
    """Plain BFS on a wall-padded grid (no boundary checks in the loop).
    s, e are stride-C indices into grid."""
    W = C + 2
    pg = bytearray(b'#' * (W * (R + 2)))
    for r in range(R):
        a = (r + 1) * W + 1
        pg[a:a + C] = grid[r * C:(r + 1) * C]
    sr, sc = divmod(s, C)
    er, ec = divmod(e, C)
    si = (sr + 1) * W + sc + 1
    ei = (er + 1) * W + ec + 1
    dist = [-1] * (W * (R + 2))
    dist[si] = 0
    q = [si]
    ap = q.append
    for u in q:
        du = dist[u] + 1
        v = u - 1
        if dist[v] < 0 and pg[v] != 35:
            if v == ei:
                return du
            dist[v] = du
            ap(v)
        v = u + 1
        if dist[v] < 0 and pg[v] != 35:
            if v == ei:
                return du
            dist[v] = du
            ap(v)
        v = u - W
        if dist[v] < 0 and pg[v] != 35:
            if v == ei:
                return du
            dist[v] = du
            ap(v)
        v = u + W
        if dist[v] < 0 and pg[v] != 35:
            if v == ei:
                return du
            dist[v] = du
            ap(v)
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
        return r if r is not None else _deque_bfs(grid, R, C, s0, e0)
    # Junction density via bit-parallel degree>=3 detection:
    # corridor mazes (few junctions) go to deque BFS.
    hasL = o & (o << 1)
    hasR = o & (o >> 1)
    hasU = o & (o << W)
    hasD = o & (o >> W)
    deg3 = (hasL & hasR & (hasU | hasD)) | (hasU & hasD & (hasL | hasR))
    jc = deg3.bit_count()
    if jc * 12 < oc:
        return _deque_bfs(grid, R, C, s0, e0)
    if abs(sr - er) + abs(sc - ec) > 24 and _e_probe(o, R, C, e, 32):
        return -1
    r = _bit_bfs(o, R, C, s, e, oc // 3 + 128)
    return r if r is not None else _deque_bfs(grid, R, C, s0, e0)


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
