"""Parity gadget for the Omega(n) query lower bound (README, Theorem 2).

Dictionary D = {aaa, ab, ba, bb}; bit 0 -> block "aaa", bit 1 -> block "abb".
Checks: (1) exhaustively for N <= 12 bits, the text is in D* iff the parity is even;
(2) for every N, by closing the state set (T[n-2], T[n-1], T[n], last block) under appending a
block: the reachable states and the invariant T[n] = 1 iff even parity.
Run: .conda/bin/python -I parity_lb.py
"""
import itertools

D, BLOCK = {"aaa", "ab", "ba", "bb"}, {0: "aaa", 1: "abb"}


def dp(s):
    T = [True] + [False] * len(s)
    for i in range(1, len(s) + 1):
        T[i] = any(l <= i and T[i - l] and s[i - l:i] in D for l in (2, 3))
    return T


for N in range(1, 13):
    for y in itertools.product((0, 1), repeat=N):
        assert dp("".join(BLOCK[b] for b in y))[-1] == (sum(y) % 2 == 0)

# state after k >= 1 blocks: (T[n-2], T[n-1], T[n], last block, parity); a new block only reads
# T[n-2..n] and the last two characters, which the last block fixes.
def step(state, b):
    t, last, par = state[:3], state[3], state[4]
    s = BLOCK[last][-2:] + BLOCK[b]
    T = [None, *t, False, False, False]          # indices: T[n-2..n+3] at offsets 1..6
    for i in range(4, 7):
        T[i] = any(T[i - l] and s[i - l - 1:i - 1] in D for l in (2, 3) if i - l >= 1)
    return (T[4], T[5], T[6], b, (par + b) % 2)

seen = set()
frontier = []
for b in (0, 1):                                  # first block from the empty prefix, by direct DP
    T = dp(BLOCK[b])
    frontier.append((T[1], T[2], T[3], b, b))
while frontier:
    st = frontier.pop()
    if st in seen: continue
    seen.add(st)
    frontier += [step(st, b) for b in (0, 1)]
for st in seen:
    assert st[2] == (st[4] == 0), st              # T[n] = 1 iff even parity
print(len(seen), "reachable states after >= 1 block:", sorted(seen, key=str))
print("parity gadget: exhaustive N <= 12 and the invariant for all N hold")
for st in sorted(seen, key=str):
    for b in (0, 1):
        print(st, "+", BLOCK[b], "->", step(st, b))
