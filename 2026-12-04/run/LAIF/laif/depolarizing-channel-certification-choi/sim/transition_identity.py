"""Exact check of the Schur-Weyl transition-measure identities used in Lemma 3:
E[c | lambda] = |lambda|/K and E[c^2 | lambda] = |lambda| + 2 c(lambda)/K, c = content of the added box,
transition probabilities p_i = (1/K) prod_{j!=i} (l_i - l_j + 1)/(l_i - l_j), l_j = lambda_j - j."""
import random
from fractions import Fraction as Fr
random.seed(3)
for trial in range(400):
    K = random.randint(1, 9)
    lam = sorted((random.randint(0, 25) for _ in range(K)), reverse=True)
    l = [lam[i] - (i + 1) for i in range(K)]
    k = sum(lam); cont = sum(j - i for i, r in enumerate(lam) for j in range(r))
    s0 = s1 = s2 = Fr(0)
    for i in range(K):
        if i > 0 and lam[i] == lam[i - 1]:
            continue                      # not addable: p_i = 0 (a factor l_i - l_{i-1} + 1 = 0)
        p = Fr(1, K)
        for j in range(K):
            if j != i: p *= Fr(l[i] - l[j] + 1, l[i] - l[j])
        c = l[i] + 1; s0 += p; s1 += p * c; s2 += p * c * c
    assert s0 == 1 and s1 == Fr(k, K) and s2 == k + Fr(2 * cont, K), (lam, s0, s1, s2)
print("ok: 400 random shapes, identities exact")
