"""Which statistics determine the energy modulo 2^k (exhaustive, small N; not part of the Lean claims).

For each N, every sign sequence (general, s_0 = +1) or every skew-symmetric one is enumerated. The script
prints the largest number of values E mod M takes on one value of a statistic: 1 means the statistic
determines the residue. Statistics: the sums over positions i = r (mod m) for m = 1, 2, 4, 8, 16.
Usage: python residue_statistics.py {general|skew} M N [N ...], e.g. skew 64 21 25.
"""
import sys

import numpy as np


def sequences(N, skew):
    if skew:
        c = (N - 1) // 2
        bits = (np.arange(2 ** (c + 1))[:, None] >> np.arange(c + 1)) & 1
        s = np.zeros((len(bits), N), int)
        s[:, : c + 1] = 1 - 2 * bits
        for j in range(1, c + 1):
            s[:, c + j] = (-1) ** j * s[:, c - j]
        return s
    bits = (np.arange(2 ** (N - 1))[:, None] >> np.arange(N - 1)) & 1
    return np.concatenate([np.ones((len(bits), 1), int), 1 - 2 * bits], 1)


def spread(keys, vals):
    seen = {}
    for k, v in zip(map(tuple, keys), vals):
        seen.setdefault(k, set()).add(int(v))
    return max(len(x) for x in seen.values())


def main():
    kind, M, Ns = sys.argv[1], int(sys.argv[2]), [int(x) for x in sys.argv[3:]]
    for N in Ns:
        s = sequences(N, kind == "skew")
        E = sum((s[:, : N - k] * s[:, k:]).sum(1) ** 2 for k in range(1, N))
        i = np.arange(N)
        row = {m: spread(np.stack([s[:, i % m == r].sum(1) for r in range(m)], 1), E % M) for m in (1, 2, 4, 8, 16)}
        print(N, row, flush=True)


if __name__ == "__main__":
    main()
