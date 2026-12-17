"""Lemma 2 padding: the scaled (3n+1) x (3k+1) matrix of a grid instance, placed in the top-left corner of a K x L matrix
(K >= 3n+1, L >= 3k+1), with a monotone staircase of ones from cell (3n, 3k) to (K-1, L-1) and zeros elsewhere, has
REACH equal to grid connectivity. Exhaustive small grids, several paddings."""
import itertools
def edge_reach(n, k, H, V):            # H[(x,y)]: edge (x,y)->(x+1,y), V[(x,y)]: (x,y)->(x,y+1); grid 0..n x 0..k
    R = {(0, 0)}
    for x in range(n + 1):
        for y in range(k + 1):
            if (x, y) in R:
                if x < n and H[(x, y)]: R.add((x + 1, y))
                if y < k and V[(x, y)]: R.add((x, y + 1))
    return (n, k) in R

def edges(n, k):
    return [(x, y) for x in range(n) for y in range(k + 1)], [(x, y) for x in range(n + 1) for y in range(k)]


def scaled(n, k, H, V):
    free = set()
    for x in range(n + 1):
        for y in range(k + 1):
            free.add((3 * x, 3 * y))
            if x < n and H[(x, y)]: free |= {(3 * x + 1, 3 * y), (3 * x + 2, 3 * y)}
            if y < k and V[(x, y)]: free |= {(3 * x, 3 * y + 1), (3 * x, 3 * y + 2)}
    return free

def reach(free, K, L):
    R = set()
    for x in range(K):
        for y in range(L):
            if (x, y) in free and ((x, y) == (0, 0) or (x - 1, y) in R or (x, y - 1) in R or (x - 1, y - 1) in R):
                R.add((x, y))
    return (K - 1, L - 1) in R

if __name__ == "__main__":
    tot = 0
    for n, k in ((1, 1), (2, 1), (2, 2)):
        he, ve = edges(n, k)
        for bits in itertools.product((0, 1), repeat=len(he) + len(ve)):
            H = dict(zip(he, bits[:len(he)])); V = dict(zip(ve, bits[len(he):]))
            for K, L in ((3 * n + 1, 3 * k + 1), (3 * n + 3, 3 * k + 1), (3 * n + 2, 3 * k + 4), (3 * n + 5, 3 * k + 3)):
                free = scaled(n, k, H, V); x, y = 3 * n, 3 * k
                while (x, y) != (K - 1, L - 1):                 # staircase: diagonal while possible, then straight
                    x, y = x + (x < K - 1), y + (y < L - 1); free.add((x, y))
                assert reach(free, K, L) == edge_reach(n, k, H, V); tot += 1
    print(f"ok: {tot} padded instances, REACH = grid connectivity")
