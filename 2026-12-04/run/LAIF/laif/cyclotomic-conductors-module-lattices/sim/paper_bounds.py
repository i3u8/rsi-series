"""Lower bounds on the work of the module algorithms of [1] at standard parameter sets, from the paper's own
explicit inequalities. [1] is reference 1 of the README.
- [1, Remark 23.9]: the canonical-filtration algorithm for a module lattice of ring degree n and rank k calls the
  Gaussian sampler of Part 1 on lattices of rank over Z greater than n^(52 k^2).
- [1, (1.1)]: the sampler's bound is T(m, beta) = m^(4 log m + 4 log log 4m) beta^C_T, so log2 T >= 4 (log2 m)^2.
- Module-LWE with module rank d and m samples is handled through a module lattice of rank k = d + m + 1
  ([1, Section 9.6]: ML-KEM-512, d = m = 2, k = 5, rank over Z > 2^10400).
Two numbers per set: (1) a genuine lower bound on the work of every terminating execution of that algorithm, since
the sampler is called on a lattice of rank > n^(52 k^2) and must at least handle a vector of that rank
([1, Remark 23.9]: "in every terminating execution"); (2) the value of the paper's running-time bound formula there,
which is an upper bound of the paper and only indicates the scale. Neither is a lower bound for other algorithms.
"""
import math

SETS = {  # name: (n, module rank d, samples m, note)
    "ML-KEM-512": (256, 2, 2, "q=3329 = 13n+1; family theorem needs n >= 2^29"),
    "ML-KEM-768": (256, 3, 3, "same"),
    "ML-KEM-1024": (256, 4, 4, "same"),
    "ML-DSA-44": (256, 4, 4, "key t is rounded (Power2Round); family theorem needs n >= 2^30"),
    "ML-DSA-65": (256, 5, 6, "same"),
    "ML-DSA-87": (256, 7, 8, "same"),
    "Falcon-512 (rank-2 NTRU module)": (512, None, None, "keys of Falcon not treated [1, 9.6]"),
    "Falcon-1024 (rank-2 NTRU module)": (1024, None, None, "same"),
}

def bounds(n, d, m):
    k = 2 if d is None else d + m + 1
    log2_rank = 52 * k * k * math.log2(n)
    return k, log2_rank, 4 * log2_rank ** 2

if __name__ == "__main__":
    k, lr, lt = bounds(256, 2, 2)
    assert k == 5 and abs(lr - 10400) < 1e-9      # matches [1, Section 9.6]
    print(f"{'set':34} {'k':>3} {'log2 work >= (rank)':>20} {'log2 of [1] bound':>19}  note")
    for name, (n, d, m, note) in SETS.items():
        k, lr, lt = bounds(n, d, m)
        print(f"{name:34} {k:3d} {lr:20.0f} {lt:19.3g}  {note}")
