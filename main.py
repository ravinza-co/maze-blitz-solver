import sys, os

_TT = bytes.maketrans(b'.SE#\n', b'11100')
_TV = bytes.maketrans(b'.SE#\n', b'\x00\x00\x00\x01\x01')
_B = 12
_M = 12
_T = 40


def _bi(o, R, C, s, e, cap):
    W = C + 1
    # side state: [lo, hi, f, avail, vis(full), d, vlo, vhi]
    A = [0, 0, 0, 0, 1 << s, 0, 0, 0]
    B = [0, 0, 0, 0, 1 << e, 0, 0, 0]
    for X, p in ((A, s), (B, e)):
        r = p // W
        lo = r - _M
        if lo < 0:
            lo = 0
        hi = r + _M + 1
        if hi > R:
            hi = R
        X[0] = lo
        X[1] = hi
        X[2] = 1 << (p - lo * W)
        X[3] = ((o >> (lo * W)) & ((1 << ((hi - lo) * W)) - 1)) ^ X[2]
        X[6] = r
        X[7] = r
    while True:
        pa = A[2].bit_count()
        pb = B[2].bit_count()
        if pa <= pb:
            X, Y = A, B
        else:
            X, Y = B, A
        reps = 4 if pa > _T and pb > _T else 1
        for _r in range(reps):
            lo, hi, f, avail, vis, d, vlo, vhi = X
            if lo == 0 and hi == R:
                vlo = 0
                vhi = R - 1
            else:
                bandlo = lo + ((f & -f).bit_length() - 1) // W
                bandhi = lo + (f.bit_length() - 1) // W
                if bandlo - _B < vlo:
                    vlo = bandlo - _B
                    if vlo < 0:
                        vlo = 0
                if bandhi + _B > vhi:
                    vhi = bandhi + _B
                    if vhi > R - 1:
                        vhi = R - 1
                newlo = bandlo - _M
                if newlo < 0:
                    newlo = 0
                newhi = bandhi + _M + 1
                if newhi > R:
                    newhi = R
                if newlo != lo or newhi != hi:
                    sh = (lo - newlo) * W
                    lo = newlo
                    hi = newhi
                    m = (1 << ((hi - lo) * W)) - 1
                    f = (f << sh) if sh > 0 else (f >> -sh)
                    avail = ((o >> (lo * W)) & m) & ~((vis >> (lo * W)) & m)
            dy = Y[5]
            if lo <= Y[7] and Y[6] < hi:
                if lo == 0 and hi == R:
                    ovw = Y[4]
                else:
                    ovw = (Y[4] >> (lo * W)) & ((1 << ((hi - lo) * W)) - 1)
                for b0 in (0, 4, 8):
                    f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
                    if f & ovw:
                        return d + b0 + 1 + dy
                    if not f:
                        return -1
                    avail ^= f
                    f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
                    if f & ovw:
                        return d + b0 + 2 + dy
                    if not f:
                        return -1
                    avail ^= f
                    f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
                    if f & ovw:
                        return d + b0 + 3 + dy
                    if not f:
                        return -1
                    avail ^= f
                    f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
                    if f & ovw:
                        return d + b0 + 4 + dy
                    if not f:
                        return -1
                    avail ^= f
            else:
                for b0 in (0, 4, 8):
                    f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
                    if not f:
                        return -1
                    avail ^= f
                    f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
                    if not f:
                        return -1
                    avail ^= f
                    f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
                    if not f:
                        return -1
                    avail ^= f
                    f = ((f << 1) | (f >> 1) | (f << W) | (f >> W)) & avail
                    if not f:
                        return -1
                    avail ^= f
            X[0] = lo
            X[1] = hi
            X[2] = f
            X[3] = avail
            X[4] = vis | (f << (lo * W))
            X[5] = d + _B
            X[6] = vlo
            X[7] = vhi
            if X[5] + dy > cap:
                return None
            if f.bit_count() > Y[2].bit_count():
                break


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
    o = int(block.translate(_TT), 2)
    W = C + 1
    n = R * C
    oc = o.bit_count()
    if oc * 3 < n * 2:
        hasL = o & (o << 1)
        hasR = o & (o >> 1)
        hasU = o & (o << W)
        hasD = o & (o >> W)
        jc = ((hasL & hasR & (hasU | hasD)) | (hasU & hasD & (hasL | hasR))).bit_count()
        if jc * 12 < oc:
            return _deque(block, R, C)
    r = _bi(o, R, C, s, e, oc // 3 + 128)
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
