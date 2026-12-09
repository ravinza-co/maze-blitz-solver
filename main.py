import sys, os
from collections import deque

_T01 = bytes(48 if i == 35 else 49 for i in range(256))

def _mask(grid, R, C):
    T = grid.translate(_T01)
    mv = memoryview(T)
    J = b'0'.join([mv[r * C:(r + 1) * C] for r in range(R)]) + b'0'
    return int(J, 2)

def _transpose(grid, R, C):
    return b''.join(grid[c::C] for c in range(C))

def _probe(o, R, C, e):
    W = C + 1
    er = e // W
    lo = er - 8
    if lo < 0: lo = 0
    hi = er + 9
    if hi > R: hi = R
    ow = (o >> (lo * W)) & ((1 << ((hi - lo) * W)) - 1)
    f = 1 << (e - lo * W)
    avail = ow ^ f
    frlo = frhi = er
    for rnd in range(32):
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
        if rnd == 15 and f.bit_count() > 14:
            return False
    return False

def _bit(o, R, C, s, e, cap, block, margin):
    W = C + 1
    sr = s // W
    er = e // W
    lo = sr - margin
    if lo < 0: lo = 0
    hi = sr + margin + 1
    if hi > R: hi = R
    f = 1 << (s - lo * W)
    avail = ((o >> (lo * W)) & ((1 << ((hi - lo) * W)) - 1)) ^ f
    visD = 0
    d = 0
    M8 = (1 << (8 * W)) - 1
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
        if bandlo - block <= er <= bandhi + block:
            ebit = (1 << (e - lo * W)) if lo * W <= e < hi * W else 0
        else:
            ebit = 0
        d0 = d
        if ebit:
            for i in range(1, block + 1):
                f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
                if f & ebit: return d0 + i
                if not f: return -1
                avail ^= f
        else:
            for i in range(1, block + 1):
                f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
                if not f: return -1
                avail ^= f
        d = d0 + block
        if d >= cap: return None

def _bit_plain(o, R, C, s, e, cap):
    W = C + 1
    f = 1 << s
    avail = o ^ f
    ebit = 1 << e
    d = 0
    while True:
        d += 1
        if d > cap: return None
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
        if f & ebit: return d
        if not f: return -1
        avail ^= f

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
    done = bytearray(len(nodes))
    while True:
        u = -1
        du = 0
        for i in range(len(nodes)):
            if not done[i] and dist[i] >= 0 and (u < 0 or dist[i] < du):
                u = i
                du = dist[i]
        if u < 0:
            return -1
        if u == ei_id:
            return du
        done[u] = 1
        for v, w in adj[u]:
            nd = du + w
            if dist[v] < 0 or nd < dist[v]:
                dist[v] = nd

def solve_maze(grid, R, C):
    s0 = grid.find(b'S')
    e0 = grid.find(b'E')
    sr, sc = divmod(s0, C)
    er, ec = divmod(e0, C)
    manh = abs(sr - er) + abs(sc - ec)
    n = R * C
    if C * 5 > R * 6 and n > 2500:
        grid = _transpose(grid, R, C)
        R, C = C, R
        s0 = grid.find(b'S')
        e0 = grid.find(b'E')
        sr, sc = divmod(s0, C)
        er, ec = divmod(e0, C)
    W = C + 1
    o = _mask(grid, R, C)
    oc = o.bit_count()
    s = (R - 1 - sr) * W + (C - sc)
    e = (R - 1 - er) * W + (C - ec)
    if n <= 1500:
        r = _bit_plain(o, R, C, s, e, oc + 64)
        return r if r is not None else _deque_level(grid, R, C, s0, e0)
    if manh <= 24 and n <= 4000:
        if manh > 16 and _probe(o, R, C, e):
            return -1
        r = _bit(o, R, C, s, e, oc // 3 + 128, 16, 16)
        return r if r is not None else _deque_level(grid, R, C, s0, e0)
    if oc * 5 >= n * 3:
        if manh > 16 and _probe(o, R, C, e):
            return -1
        deg4 = (o & (o << 1) & (o >> 1) & (o << W) & (o >> W)).bit_count()
        if deg4 * 20 < oc:
            return _deque_level(grid, R, C, s0, e0)
        if deg4 * 10 >= oc * 6 and oc >= 9000:
            r = _bit(o, R, C, s, e, oc // 3 + 128, 24, 26)
            return r if r is not None else _deque_level(grid, R, C, s0, e0)
        r = _bit(o, R, C, s, e, oc // 3 + 128, 16, 16)
        return r if r is not None else _deque_level(grid, R, C, s0, e0)
    hasL = o & (o << 1)
    hasR = o & (o >> 1)
    hasU = o & (o << W)
    hasD = o & (o >> W)
    jc = ((hasL & hasR & (hasU | hasD)) | (hasU & hasD & (hasL | hasR))).bit_count()
    if jc <= 30 and oc >= 1500:
        deg1 = (o & ~((hasL & hasR) | (hasL & hasU) | (hasL & hasD) | (hasR & hasU) | (hasR & hasD) | (hasU & hasD))).bit_count()
        if deg1 <= 100:
            return _contract(grid, R, C, s0, e0)
    if jc * 1000 < oc * 55:
        return _deque_level(grid, R, C, s0, e0)
    if manh > 16 and _probe(o, R, C, e):
        return -1
    if jc * 10 > oc * 9:
        deg4 = (hasL & hasR & hasU & hasD).bit_count()
        if deg4 * 20 < oc:
            return _deque_level(grid, R, C, s0, e0)
        if deg4 * 10 >= oc * 6 and oc >= 9000:
            r = _bit(o, R, C, s, e, oc // 3 + 128, 24, 26)
            return r if r is not None else _deque_level(grid, R, C, s0, e0)
    r = _bit(o, R, C, s, e, oc // 3 + 128, 16, 16)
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
    T = int(toks[0])
    i = 1
    for _ in range(T):
        R = int(toks[i]); C = int(toks[i + 1]); i += 2
        grid = b''.join(toks[i:i + R]); i += R
        out.append(str(solve_maze(grid, R, C)))
    with open(outp, 'w') as fh:
        fh.write('\n'.join(out) + '\n')

if __name__ == '__main__':
    main()
