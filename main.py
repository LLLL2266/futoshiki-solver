import os
import sys

_N_RANGE = range(4, 9)
FULL_MASK = {}
GT_ALLOWED = {}
LT_ALLOWED = {}
ROW_UNITS = {}
COL_UNITS = {}
UNITS = {}
PEERS = {}
BIT_COUNT = [0] * 256
MIN_BIT_LEN = [0] * 256
MAX_BIT_LEN = [0] * 256
BIT_STR = [""] * 257

for i in range(1, 256):
    BIT_COUNT[i] = i.bit_count()
    MIN_BIT_LEN[i] = (i & -i).bit_length()
    MAX_BIT_LEN[i] = i.bit_length()

for v in range(1, 9):
    BIT_STR[1 << (v - 1)] = str(v)

for n in _N_RANGE:
    full = (1 << n) - 1
    FULL_MASK[n] = full
    gt_map = [0] * (n + 1)
    lt_map = [0] * (n + 1)
    for v in range(1, n + 1):
        gt_map[v] = full & ~((1 << v) - 1)
        lt_map[v] = (1 << (v - 1)) - 1
    GT_ALLOWED[n] = gt_map
    LT_ALLOWED[n] = lt_map

    rows = [[r * n + c for c in range(n)] for r in range(n)]
    cols = [[r * n + c for r in range(n)] for c in range(n)]
    ROW_UNITS[n] = rows
    COL_UNITS[n] = cols
    UNITS[n] = rows + cols

    peers = []
    for cell in range(n * n):
        r, c = divmod(cell, n)
        p = set()
        for cc in range(n):
            if cc != c:
                p.add(r * n + cc)
        for rr in range(n):
            if rr != r:
                p.add(rr * n + c)
        peers.append(list(p))
    PEERS[n] = peers


def propagate(dom, n, lt_neighbors, gt_neighbors, q, in_q, stamp):
    peers_n = PEERS[n]
    gt_all = GT_ALLOWED[n]
    lt_all = LT_ALLOWED[n]
    units_n = UNITS[n]

    head = 0
    while head < len(q):
        u = q[head]
        head += 1
        in_q[u] = 0

        du = dom[u]
        if du == 0:
            return False

        if (du & (du - 1)) == 0:
            for p in peers_n[u]:
                dp = dom[p]
                if dp & du:
                    ndp = dp & ~du
                    if ndp == 0:
                        return False
                    dom[p] = ndp
                    if in_q[p] != stamp:
                        in_q[p] = stamp
                        q.append(p)

        for v in lt_neighbors[u]:
            allowed = gt_all[MIN_BIT_LEN[dom[u]]]
            dv = dom[v]
            if dv & ~allowed:
                ndv = dv & allowed
                if ndv == 0:
                    return False
                dom[v] = ndv
                if in_q[v] != stamp:
                    in_q[v] = stamp
                    q.append(v)

        for w in gt_neighbors[u]:
            allowed = lt_all[MAX_BIT_LEN[dom[u]]]
            dw = dom[w]
            if dw & ~allowed:
                ndw = dw & allowed
                if ndw == 0:
                    return False
                dom[w] = ndw
                if in_q[w] != stamp:
                    in_q[w] = stamp
                    q.append(w)

        if head >= len(q):
            changed = False
            for unit in units_n:
                seen_once = 0
                seen_twice = 0
                for cell in unit:
                    d = dom[cell]
                    seen_twice |= seen_once & d
                    seen_once |= d
                candidates = seen_once & ~seen_twice
                if candidates:
                    for cell in unit:
                        d = dom[cell]
                        overlap = d & candidates
                        if overlap and (overlap & (overlap - 1)) == 0:
                            if d != overlap:
                                dom[cell] = overlap
                                changed = True
                                if overlap == 0:
                                    return False
                                if in_q[cell] != stamp:
                                    in_q[cell] = stamp
                                    q.append(cell)
            if changed:
                continue

    for d in dom:
        if d == 0:
            return False
    return True


def solve_dfs(dom, n, lt_neighbors, gt_neighbors, stamp):
    min_bits = 999
    best_cell = -1
    for i, d in enumerate(dom):
        bc = BIT_COUNT[d]
        if bc > 1:
            if bc < min_bits:
                min_bits = bc
                best_cell = i
                if bc == 2:
                    break

    if best_cell == -1:
        return dom

    d_best = dom[best_cell]
    bit = 1
    while bit <= d_best:
        if d_best & bit:
            saved = list(dom)
            dom[best_cell] = bit
            q = [best_cell]
            in_q = [0] * (n * n)
            in_q[best_cell] = stamp
            stamp += 1
            if propagate(dom, n, lt_neighbors, gt_neighbors, q, in_q, stamp):
                res = solve_dfs(dom, n, lt_neighbors, gt_neighbors, stamp)
                if res is not None:
                    return res
            dom[:] = saved
        bit <<= 1
    return None


def solve_puzzle(n, k, givens, inequalities):
    full = FULL_MASK[n]
    dom = [full] * (n * n)

    lt_neighbors = [[] for _ in range(n * n)]
    gt_neighbors = [[] for _ in range(n * n)]

    q = []
    in_q = [0] * (n * n)
    stamp = 1

    for r1, c1, r2, c2 in inequalities:
        u = r1 * n + c1
        v = r2 * n + c2
        lt_neighbors[u].append(v)
        gt_neighbors[v].append(u)

    for i, val in enumerate(givens):
        if val != 0:
            b = 1 << (val - 1)
            dom[i] = b
            q.append(i)
            in_q[i] = stamp

    for r1, c1, r2, c2 in inequalities:
        u = r1 * n + c1
        v = r2 * n + c2
        if in_q[u] != stamp:
            in_q[u] = stamp
            q.append(u)
        if in_q[v] != stamp:
            in_q[v] = stamp
            q.append(v)

    stamp += 1
    if not propagate(dom, n, lt_neighbors, gt_neighbors, q, in_q, stamp):
        return None

    return solve_dfs(dom, n, lt_neighbors, gt_neighbors, stamp)


def process_content(text):
    if text.startswith("\ufeff"):
        text = text[1:]
    tokens = text.split()
    if not tokens:
        return ""

    it = iter(tokens)
    t_str = next(it, None)
    if t_str is None:
        return ""

    T = int(t_str)
    out_lines = []

    for _ in range(T):
        n_str = next(it, None)
        if n_str is None:
            break
        n = int(n_str)
        k = int(next(it))

        nn = n * n
        givens = [int(next(it)) for _ in range(nn)]
        inequalities = [
            (int(next(it)), int(next(it)), int(next(it)), int(next(it)))
            for _ in range(k)
        ]

        solved = solve_puzzle(n, k, givens, inequalities)
        if solved is not None:
            bs = BIT_STR
            for r in range(n):
                base = r * n
                out_lines.append(" ".join(bs[solved[base + c]] for c in range(n)))

    return "\n".join(out_lines) + ("\n" if out_lines else "")


def main():
    input_dir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    output_dir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")

    in_files = []
    try:
        if os.path.isdir(input_dir):
            for entry in sorted(os.scandir(input_dir), key=lambda e: e.name):
                if entry.name.endswith(".in") and entry.is_file():
                    in_files.append(entry.path)
    except OSError:
        pass

    if in_files:
        os.makedirs(output_dir, exist_ok=True)
        for path in in_files:
            base = os.path.basename(path)
            out_path = os.path.join(output_dir, base[:-3] + ".out")
            try:
                with open(path, "rb") as f:
                    raw = f.read()
                if raw.startswith(b"\xef\xbb\xbf"):
                    raw = raw[3:]
                text = raw.decode("utf-8", errors="replace")
                out_text = process_content(text)
            except Exception:
                out_text = ""
            with open(out_path, "w", encoding="utf-8") as f:
                f.write(out_text)
    else:
        raw = sys.stdin.buffer.read()
        if raw.startswith(b"\xef\xbb\xbf"):
            raw = raw[3:]
        text = raw.decode("utf-8", errors="replace")
        sys.stdout.write(process_content(text))


if __name__ == "__main__":
    main()
