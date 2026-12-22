"""Conferência numérica (NÃO é prova) de CM01D.
(1) Hasse: para p < 400 primo, 1 ≤ N ≤ 12, p ∤ 6N: a_p = p + 1 − #E_N(F_p), a_p² ≤ 4p, e, se p ≡ 1 (mod 3),
    existe d inteiro com a_p² + 3d² = 4p.
(2) Aritmética de v_p(Δ), Δ = −2¹²·3⁹·N⁴: para N ≤ 2000 e p | 6N, a condição do teorema
    (p = 3 ou 3 ∤ v_p(N)) implica 12 ∤ v_p(Δ)."""
from math import isqrt
def primos(n): return [q for q in range(2, n) if all(q % d for d in range(2, isqrt(q) + 1))]
def v(p, n):
    k = 0
    while n % p == 0: n //= p; k += 1
    return k
casos = falhas = 0
for p in primos(400):
    if p in (2, 3): continue
    sq = {}
    for y in range(p): sq[y*y % p] = sq.get(y*y % p, 0) + 1
    for N in range(1, 13):
        if (6*N) % p == 0: continue
        c = 432*N*N % p
        ap = p + 1 - (1 + sum(sq.get((x**3 - c) % p, 0) for x in range(p)))
        ok = ap*ap <= 4*p
        if p % 3 == 1:
            r = 4*p - ap*ap
            ok = ok and r % 3 == 0 and isqrt(r // 3)**2 == r // 3
        else:
            ok = ok and ap == 0
        casos += 1; falhas += not ok
print(f"(1) Hasse: casos={casos} falhas={falhas}")
casos = falhas = 0
for N in range(1, 2001):
    D = 2**12 * 3**9 * N**4
    for p in primos(6*N + 1):
        if (6*N) % p: continue
        if p == 3 or v(p, N) % 3 != 0:
            casos += 1; falhas += (v(p, D) % 12 == 0)
print(f"(2) v_p(Δ): casos={casos} falhas={falhas}")
