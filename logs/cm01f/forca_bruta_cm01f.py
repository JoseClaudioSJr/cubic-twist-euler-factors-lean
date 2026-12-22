"""Conferência numérica (NÃO é prova) de CM01F:
(1) identidade da troca X = m²X′, Y = m³Y′ entre E_{m³M} e E_M, em grade de inteiros;
(2) para p primo < 200, p ∤ 6mM, 1 ≤ |m| ≤ 4, 1 ≤ M ≤ 12: #E_{m³M}(F_p) = #E_M(F_p);
(3) cubeReduce: N = p^{3k}·M com v_p(M) < 3, para N ≤ 3000 e p | N."""
def primos(n): return [q for q in range(2, n) if all(q % d for d in range(2, int(q**.5)+1))]
def cnt(p, N):
    c = 432*N*N % p
    return 1 + sum(1 for x in range(p) for y in range(p) if (y*y - x**3 + c) % p == 0)
def v(p, n):
    k = 0
    while n % p == 0: n //= p; k += 1
    return k
f1 = sum(1 for m in range(1, 5) for M in range(1, 13) for x in range(-4, 5) for y in range(-4, 5)
         if (m**3*y)**2 - ((m*m*x)**3 - 432*(m**3*M)**2) != m**6*(y*y - (x**3 - 432*M*M)))
c2 = f2 = 0
for p in primos(200):
    for m in (1, 2, 3, 4):
        for M in range(1, 13):
            if (6*m*M) % p == 0: continue
            c2 += 1; f2 += cnt(p, m**3*M) != cnt(p, M)
c3 = f3 = 0
for N in range(1, 3001):
    for p in primos(N+1):
        if N % p: continue
        k = v(p, N) // 3; M = N // p**(3*k)
        c3 += 1; f3 += not (N == p**(3*k)*M and v(p, M) < 3)
print(f"(1) troca: falhas={f1}"); print(f"(2) contagens: casos={c2} falhas={f2}"); print(f"(3) cubeReduce: casos={c3} falhas={f3}")
