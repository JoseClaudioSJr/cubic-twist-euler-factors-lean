"""Conferência numérica (não é prova) de CM01B:
para p ≡ 1 (mod 3), p ∤ 6N:  a_p(E_N) = p + 1 − #E_N(F_p) = −2 Re(χ(N)² J(χ,χ)),
com χ cúbico (χ(g^k) = ω^k, g gerador) e J(χ,χ) = Σ_t χ(t) χ(1−t), χ(0) = 0.
Testa os dois caracteres cúbicos (χ e χ²)."""
import cmath

LIMITE, NMAX = 400, 12

def primos(n):
    return [q for q in range(2, n) if all(q % d for d in range(2, int(q**0.5) + 1))]

def gerador(p):
    fatores = {q for q in primos(p) if (p - 1) % q == 0}
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fatores):
            return g

casos, falhas, pior = 0, [], 0.0
w = cmath.exp(2j * cmath.pi / 3)
for p in primos(LIMITE):
    if p % 3 != 1:
        continue
    g = gerador(p)
    log = {pow(g, k, p): k for k in range(p - 1)}
    quadrados = {}
    for y in range(p):
        quadrados[y * y % p] = quadrados.get(y * y % p, 0) + 1
    for e in (1, 2):  # χ e χ²
        chi = lambda a: 0 if a % p == 0 else w ** (e * log[a % p])
        J = sum(chi(t) * chi(1 - t) for t in range(p))
        for N in range(1, NMAX + 1):
            if (6 * N) % p == 0:
                continue
            afim = sum(quadrados.get((x**3 - 432 * N * N) % p, 0) for x in range(p))
            ap = p + 1 - (afim + 1)
            formula = -2 * (chi(N) ** 2 * J).real
            casos += 1
            pior = max(pior, abs(ap - formula))
            if abs(ap - formula) > 1e-6:
                falhas.append((p, e, N, ap, formula))

print(f"p ≡ 1 (mod 3), p < {LIMITE}, 1 ≤ N ≤ {NMAX}, χ e χ²: {casos} casos, {len(falhas)} falhas, "
      f"maior desvio {pior:.2e}")
print("exemplo p = 7, N = 1: a_7 =", 7 + 1 - (sum(1 for x in range(7) for y in range(7)
      if (y * y - x**3 + 432) % 7 == 0) + 1))
assert not falhas, falhas[:5]
