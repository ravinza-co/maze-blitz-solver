import sys
import os

# Translate table: '#' -> '0', everything else -> '1' (open cell).
_T01 = bytes(48 if i == 35 else 49 for i in range(256))
_CHUNK = 32  # window rows per extension step


def _deque_bfs(grid, R, C, s, e):
    """Plain BFS on a wall-padded grid (no boundary checks in the loop)."""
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
        for v in (u - 1, u + 1, u - W, u + W):
            if dist[v] < 0 and pg[v] != 35:
                if v == ei:
                    return du
                dist[v] = du
                ap(v)
    return -1


def _bit_full(o, R, C, s, e, limit):
    """Bit-parallel BFS on the full grid. None if rounds exceed limit."""
    full = (1 << (R * C)) - 1
    if C == 1:
        nf = nl = 0
    else:
        col0 = full // ((1 << C) - 1)
        nf = full ^ col0
        nl = full ^ (col0 << (C - 1))
    ebit = 1 << e
    f = 1 << s
    avail = o ^ f
    d = 0
    while True:
        d += 1
        if d > limit:
            return None
        f = (((f & nl) << 1) | ((f & nf) >> 1) | (f << C) | (f >> C)) & avail
        if f & ebit:
            return d
        if not f:
            return -1
        avail ^= f

def _bidir_bfs(O, R, C, s, e, limit):
    """Bidirectional bit-parallel BFS, each side on its own row window.
    Strict alternation; None if total expansions exceed limit."""
    sr = s // C
    er = e // C
    full = (1 << (R * C)) - 1
    col0f = full // ((1 << C) - 1) if C > 1 else full

    loA = sr - 16
    if loA < 0:
        loA = 0
    hiA = sr + 17
    if hiA > R:
        hiA = R
    fA = 1 << (s - loA * C)
    vA = fA
    dA = 0
    frloA = frhiA = sr
    wmA = (1 << ((hiA - loA) * C)) - 1
    oA = (O >> (loA * C)) & wmA
    if C == 1:
        nfA = nlA = 0
    else:
        cA = col0f & wmA
        nfA = wmA ^ cA
        nlA = wmA ^ (cA << (C - 1))
    avA = oA & ~vA

    loB = er - 16
    if loB < 0:
        loB = 0
    hiB = er + 17
    if hiB > R:
        hiB = R
    fB = 1 << (e - loB * C)
    vB = fB
    dB = 0
    frloB = frhiB = er
    wmB = (1 << ((hiB - loB) * C)) - 1
    oB = (O >> (loB * C)) & wmB
    if C == 1:
        nfB = nlB = 0
    else:
        cB = col0f & wmB
        nfB = wmB ^ cB
        nlB = wmB ^ (cB << (C - 1))
    avB = oB & ~vB

    total = 0
    while True:
        # --- expand A ---
        if frloA == loA and loA > 0:
            k = _CHUNK if loA >= _CHUNK else loA
            loA -= k
            fA <<= k * C
            vA <<= k * C
            wmA = (1 << ((hiA - loA) * C)) - 1
            oA = (O >> (loA * C)) & wmA
            if C > 1:
                cA = col0f & wmA
                nfA = wmA ^ cA
                nlA = wmA ^ (cA << (C - 1))
            avA = oA & ~vA
        if frhiA == hiA - 1 and hiA < R:
            hiA += _CHUNK
            if hiA > R:
                hiA = R
            wmA = (1 << ((hiA - loA) * C)) - 1
            oA = (O >> (loA * C)) & wmA
            if C > 1:
                cA = col0f & wmA
                nfA = wmA ^ cA
                nlA = wmA ^ (cA << (C - 1))
            avA = oA & ~vA
        total += 1
        if total > limit:
            return None
        newA = (((fA & nlA) << 1) | ((fA & nfA) >> 1) | (fA << C) | (fA >> C)) & avA
        dA += 1
        if not newA:
            return -1
        if frloA > loA:
            frloA -= 1
        if frhiA < hiA - 1:
            frhiA += 1
        if frloA <= frhiB and frloB <= frhiA:
            sh = (loA - loB) * C
            nb = (newA << sh) if sh >= 0 else (newA >> -sh)
            if nb & fB:
                return dA + dB
            if nb & vB:
                return dA + dB - 1
        vA |= newA
        avA ^= newA
        fA = newA
        # --- expand B ---
        if frloB == loB and loB > 0:
            k = _CHUNK if loB >= _CHUNK else loB
            loB -= k
            fB <<= k * C
            vB <<= k * C
            wmB = (1 << ((hiB - loB) * C)) - 1
            oB = (O >> (loB * C)) & wmB
            if C > 1:
                cB = col0f & wmB
                nfB = wmB ^ cB
                nlB = wmB ^ (cB << (C - 1))
            avB = oB & ~vB
        if frhiB == hiB - 1 and hiB < R:
            hiB += _CHUNK
            if hiB > R:
                hiB = R
            wmB = (1 << ((hiB - loB) * C)) - 1
            oB = (O >> (loB * C)) & wmB
            if C > 1:
                cB = col0f & wmB
                nfB = wmB ^ cB
                nlB = wmB ^ (cB << (C - 1))
            avB = oB & ~vB
        total += 1
        if total > limit:
            return None
        newB = (((fB & nlB) << 1) | ((fB & nfB) >> 1) | (fB << C) | (fB >> C)) & avB
        dB += 1
        if not newB:
            return -1
        if frloB > loB:
            frloB -= 1
        if frhiB < hiB - 1:
            frhiB += 1
        if frloB <= frhiA and frloA <= frhiB:
            sh = (loB - loA) * C
            nb = (newB << sh) if sh >= 0 else (newB >> -sh)
            if nb & fA:
                return dB + dA
            if nb & vA:
                return dB + dA - 1
        vB |= newB
        avB ^= newB
        fB = newB


def _contract_bfs(grid, R, C, s, e):
    """Shortest path via corridor contraction: nodes are cells whose
    degree is not 2 (plus S and E); edges are deg-2 corridor lengths.
    Exact on any grid graph; used only for near-junction-free mazes."""
    from heapq import heappush, heappop
    W = C + 2
    H = R + 2
    pg = bytearray(b'#' * (W * H))
    for r in range(R):
        a = (r + 1) * W + 1
        pg[a:a + C] = grid[r * C:(r + 1) * C]
    sr, sc = divmod(s, C)
    er, ec = divmod(e, C)
    si = (sr + 1) * W + sc + 1
    ei = (er + 1) * W + ec + 1
    o = int(bytes(pg).translate(_T01)[::-1], 2)
    n = W * H
    full = (1 << n) - 1
    col0 = full // ((1 << W) - 1)
    nf = full ^ col0
    nl = full ^ (col0 << (W - 1))
    hasL = (o << 1) & nf
    hasR = (o >> 1) & nl
    hasU = (o << W) & full
    hasD = o >> W
    deg2 = ((hasL & hasR & ~hasU & ~hasD) | (hasU & hasD & ~hasL & ~hasR)
            | (hasL & hasU & ~hasR & ~hasD) | (hasL & hasD & ~hasR & ~hasU)
            | (hasR & hasU & ~hasL & ~hasD) | (hasR & hasD & ~hasL & ~hasU))
    nodes_mask = (o & ~deg2) | (1 << si) | (1 << ei)
    node_id = {}
    nodes = []
    m = nodes_mask
    while m:
        b = m & -m
        idx = b.bit_length() - 1
        node_id[idx] = len(nodes)
        nodes.append(idx)
        m ^= b
    adj = [[] for _ in nodes]
    marked = bytearray(n)
    for ui, u in enumerate(nodes):
        for v in (u - 1, u + 1, u - W, u + W):
            if pg[v] == 35:
                continue
            vi = node_id.get(v)
            if vi is not None:
                if vi > ui:
                    adj[ui].append((vi, 1))
                    adj[vi].append((ui, 1))
                continue
            if marked[v]:
                continue
            prev = u
            cur = v
            length = 1
            marked[cur] = 1
            while cur not in node_id:
                for w in (cur - 1, cur + 1, cur - W, cur + W):
                    if w != prev and pg[w] != 35:
                        prev, cur = cur, w
                        break
                length += 1
                if cur not in node_id:
                    marked[cur] = 1
            wi = node_id[cur]
            if wi != ui:
                adj[ui].append((wi, length))
                adj[wi].append((ui, length))
    s_id = node_id[si]
    e_id = node_id[ei]
    dist = [-1] * len(nodes)
    dist[s_id] = 0
    pq = [(0, s_id)]
    while pq:
        du, u = heappop(pq)
        if u == e_id:
            return du
        if du != dist[u]:
            continue
        for vi, w in adj[u]:
            nd = du + w
            if dist[vi] < 0 or nd < dist[vi]:
                dist[vi] = nd
                heappush(pq, (nd, vi))
    return -1


def solve_maze(grid, R, C):
    """grid: bytes of length R*C over {'.', '#', 'S', 'E'}.
    Returns min 4-directional steps S->E, or -1."""
    s = grid.find(b'S')
    e = grid.find(b'E')
    if s < 0 or e < 0:
        return -1
    if s == e:
        return 0
    # Bit i (i = r*C + c) set iff cell i is open.
    o = int(grid.translate(_T01)[::-1], 2)
    n = R * C
    oc = o.bit_count()
    limit = oc // 10 + 32
    if n <= 1500:
        r = _bit_full(o, R, C, s, e, limit)
        return r if r is not None else _deque_bfs(grid, R, C, s, e)
    jc_dense = False
    if n > 1500:
        full = (1 << n) - 1
        if C == 1:
            nf = nl = 0
        else:
            col0 = full // ((1 << C) - 1)
            nf = full ^ col0
            nl = full ^ (col0 << (C - 1))
        hasL = (o << 1) & nf
        hasR = (o >> 1) & nl
        hasU = (o << C) & full
        hasD = o >> C
        deg3 = (hasL & hasR & (hasU | hasD)) | (hasU & hasD & (hasL | hasR))
        jc = (deg3 & o).bit_count()
        jc_dense = jc * 5 >= oc * 3
        if jc * 40 < oc:
            return _contract_bfs(grid, R, C, s, e)
        if jc * 12 < oc:
            return _deque_bfs(grid, R, C, s, e)
    sr, sc = divmod(s, C)
    er, ec = divmod(e, C)
    if R > 64 and jc_dense and abs(sr - er) + abs(sc - ec) > 12:
        r = _bidir_bfs(o, R, C, s, e, limit)
    else:
        r = _bit_full(o, R, C, s, e, limit)
    return r if r is not None else _deque_bfs(grid, R, C, s, e)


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
    if toks:
        T = int(toks[0])
        i = 1
        for _ in range(T):
            R = int(toks[i])
            C = int(toks[i + 1])
            i += 2
            grid = b''.join(toks[i:i + R])
            i += R
            ap(str(solve_maze(grid, R, C)))
    with open(outp, 'w') as fh:
        fh.write('\n'.join(out) + ('\n' if out else ''))


if __name__ == '__main__':
    main()
