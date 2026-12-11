import sys, os

# Maze v7: subtractive redesign of the v4 bit-BFS solver.
# Parse by byte offsets, mask via one C-level translate+int(,2),
# windowed bit BFS core (block 12 / margin 12), probe folded into the
# core with a cap, deque fallback on the padded block layout.
# Imports are sys/os only; no clocks, no randomness: byte-identical
# output across runs.

_TT = bytes.maketrans(b'.SE#\n', b'11100')
_TV = bytes.maketrans(b'.SE#\n', b'\x00\x00\x00\x01\x01')
_M = 12  # window margin in rows; block rounds per adjust = _M


def _bit(o, R, C, s, e, cap, ab=0):
    W = C + 1
    sr = s // W
    er = e // W
    lo = sr - _M
    if lo < 0:
        lo = 0
    hi = sr + _M + 1
    if hi > R:
        hi = R
    ow = (o >> (lo * W)) & ((1 << ((hi - lo) * W)) - 1)
    f = 1 << (s - lo * W)
    avail = ow ^ f
    visD = 0
    d = 0
    while True:
        rmin = ((f & -f).bit_length() - 1) // W
        rmax = (f.bit_length() - 1) // W
        bandlo = lo + rmin
        bandhi = lo + rmax
        newlo = bandlo - 12
        if newlo < 0:
            newlo = 0
        newhi = bandhi + 13
        if newhi > R:
            newhi = R
        if newlo > lo:
            k = newlo - lo
            m = (1 << (k * W)) - 1
            visD |= ((ow & m) ^ (avail & m)) << (lo * W)
            ow >>= k * W
            avail >>= k * W
            f >>= k * W
            lo = newlo
        if newhi < hi:
            m = (1 << ((hi - newhi) * W)) - 1
            sh = (newhi - lo) * W
            visD |= (((ow >> sh) & m) ^ ((avail >> sh) & m)) << (newhi * W)
            wm = (1 << ((newhi - lo) * W)) - 1
            ow &= wm
            avail &= wm
            hi = newhi
        if newlo < lo:
            k = lo - newlo
            m = (1 << (k * W)) - 1
            sl = (o >> (newlo * W)) & m
            f <<= k * W
            avail = (avail << (k * W)) | (sl & ~((visD >> (newlo * W)) & m))
            ow = (ow << (k * W)) | sl
            lo = newlo
        if newhi > hi:
            m = (1 << ((newhi - hi) * W)) - 1
            sl = (o >> (hi * W)) & m
            sh = (hi - lo) * W
            avail |= (sl & ~((visD >> (hi * W)) & m)) << sh
            ow |= sl << sh
            hi = newhi
        ebit = (1 << (e - lo * W)) if bandlo - 12 <= er <= bandhi + 12 else 0
        d0 = d
        if ebit:
            for i in range(1, 13):
                f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
                if f & ebit:
                    return d0 + i
                avail ^= f
        else:
            for i in range(1, 13):
                f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
                avail ^= f
        if not f:
            return -1
        d = d0 + 12
        if d >= cap:
            return None
        if ab and d == 24 and f.bit_count() > 20:
            return None


def _plain(o, W, s, e):
    f = 1 << s
    avail = o ^ f
    ebit = 1 << e
    d = 0
    while True:
        d += 1
        f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
        if f & ebit:
            return d
        if not f:
            return -1
        avail ^= f


def _deque(block, R, C):
    W = C + 1
    pad = b'\n' * W
    dist = list((pad + block + pad).translate(_TV))
    si = W + block.find(b'S')
    ei = W + block.find(b'E')
    dist[si] = 2
    q = [si]
    ap = q.append
    for u in q:
        du = dist[u] + 1
        v = u - 1
        if not dist[v]:
            if v == ei:
                return du - 2
            dist[v] = du
            ap(v)
        v = u + 1
        if not dist[v]:
            if v == ei:
                return du - 2
            dist[v] = du
            ap(v)
        v = u - W
        if not dist[v]:
            if v == ei:
                return du - 2
            dist[v] = du
            ap(v)
        v = u + W
        if not dist[v]:
            if v == ei:
                return du - 2
            dist[v] = du
            ap(v)
    return -1


def solve(block, R, C):
    si = block.find(b'S')
    ei = block.find(b'E')
    if si < 0 or ei < 0:
        return -1
    tot = len(block)
    s = tot - 1 - si
    e = tot - 1 - ei
    if s == e:
        return 0
    o = int(block.translate(_TT), 2)
    W = C + 1
    n = R * C
    oc = o.bit_count()
    if n <= 1500:
        return _plain(o, W, s, e)
    if oc * 3 < n * 2:
        hasL = o & (o << 1)
        hasR = o & (o >> 1)
        hasU = o & (o << W)
        hasD = o & (o >> W)
        jc = ((hasL & hasR & (hasU | hasD)) | (hasU & hasD & (hasL | hasR))).bit_count()
        if jc * 12 < oc:
            return _deque(block, R, C)
    r = _bit(o, R, C, e, s, 36, 1)
    if r is not None:
        return r
    r = _bit(o, R, C, s, e, oc // 3 + 128)
    return r if r is not None else _deque(block, R, C)


def main():
    if len(sys.argv) > 2:
        inp = sys.argv[1]
        outp = sys.argv[2]
    else:
        name = os.listdir('/input')[0]
        inp = '/input/' + name
        outp = '/output/' + name[:-3] + '.out'
    with open(inp, 'rb') as fh:
        data = fh.read()
    out = []
    ap = out.append
    pos = data.find(b'\n')
    T = int(data[:pos])
    pos += 1
    for _ in range(T):
        nl = data.find(b'\n', pos)
        sp = data.find(b' ', pos)
        R = int(data[pos:sp])
        C = int(data[sp + 1:nl])
        pos = nl + 1
        ln = R * (C + 1)
        ap(str(solve(data[pos:pos + ln], R, C)))
        pos += ln
    with open(outp, 'w') as fh:
        fh.write('\n'.join(out) + ('\n' if out else ''))


if __name__ == '__main__':
    main()
