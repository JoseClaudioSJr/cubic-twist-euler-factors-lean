"""Conferência numérica (NÃO é prova) de CM01C, aritmética exata em ℤ[ω] (sem ponto flutuante).
Para p ≡ 1 (mod 3), p < LIMITE, e cada χ cúbico (χ(g^k) = ω^{ek}, e = 1, 2):
  J(χ,χ) = a + bω com a ≡ −1, b ≡ 0 (mod 3), a² − ab + b² = p;
  para 1 ≤ N ≤ NMAX, p ∤ 6N: χ(N)² J = c + dω, c² − cd + d² = p e
  a_p = p + 1 − #E_N(F_p) = d − 2c, onde E_N : y² = x³ − 432N² (contagem direta)."""
LIMITE, NMAX = 400, 12

def primos(n):
    return [q for q in range(2, n) if all(q % d for d in range(2, int(q**0.5) + 1))]

def gerador(p):
    fs = {q for q in primos(p) if (p - 1) % q == 0}
    return next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1 for q in fs))

# ℤ[ω] como pares (a, b) = a + bω, ω² = −1 − ω
def mul(x, y):
    a, b = x; c, d = y
    return (a * c - b * d, a * d + b * c - b * d)
W = [(1, 0), (0, 1), (-1, -1)]  # ω^0, ω^1, ω^2

casos = falhas = 0
for p in primos(LIMITE):
    if p % 3 != 1:
        continue
    g = gerador(p)
    log = {pow(g, k, p): k for k in range(p - 1)}
    sq = {}
    for y in range(p):
        sq[y * y % p] = sq.get(y * y % p, 0) + 1
    for e in (1, 2):
        ex = lambda t: None if t % p == 0 else (e * log[t % p]) % 3
        J = [0, 0]
        for t in range(p):
            i, j = ex(t), ex(1 - t)
            if i is None or j is None:
                continue
            u = W[(i + j) % 3]; J[0] += u[0]; J[1] += u[1]
        a, b = J
        ok = (a + 1) % 3 == 0 and b % 3 == 0 and a * a - a * b + b * b == p
        for N in range(1, NMAX + 1):
            if (6 * N) % p == 0:
                continue
            c, d = mul(W[(2 * ex(N)) % 3], (a, b))
            cN = 432 * N * N % p
            pontos = 1 + sum(sq.get((x ** 3 - cN) % p, 0) for x in range(p))
            ap = p + 1 - pontos
            casos += 1
            if not (ok and c * c - c * d + d * d == p and ap == d - 2 * c):
                falhas += 1
                print("FALHA", p, e, N, (a, b), (c, d), ap)
print(f"casos={casos} falhas={falhas}")
