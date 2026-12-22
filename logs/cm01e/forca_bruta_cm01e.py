"""Conferência numérica (NÃO é prova) das contas de O-D1, para N ímpar, |N| ≤ 999:
(a) 27N² + 1 ≡ 0 (mod 4) e e = (27N²+1)/4 é ímpar;
(b) X = 4x, Y = 8y + 4 leva y² + y = x³ − e em Y² = X³ − 432N² (identidade em polinômios,
    testada em uma grade de inteiros x, y);
(c) Δ(y² + y = x³ − e) = −3⁹N⁴ (fórmulas de Silverman com a₁=a₂=a₄=0, a₃=1, a₆=−e);
(d) #{(x,y) ∈ 𝔽₂² : y² + y = x³ − e} + 1 = 3."""
casos = falhas = 0
for N in range(-999, 1000, 2):
    ok = (27*N*N + 1) % 4 == 0
    e = (27*N*N + 1) // 4
    ok = ok and e % 2 == 1
    ok = ok and all((8*y+4)**2 - ((4*x)**3 - 432*N*N) == 64*((y*y + y) - (x**3 - e))
                    for x in range(-3, 4) for y in range(-3, 4))
    a6 = -e; b2 = 0; b4 = 0; b6 = 1 + 4*a6; b8 = 0
    D = -b2*b2*b8 - 8*b4**3 - 27*b6*b6 + 9*b2*b4*b6
    ok = ok and D == -3**9 * N**4
    pts = 1 + sum(1 for x in range(2) for y in range(2) if (y*y + y - x**3 + e) % 2 == 0)
    ok = ok and pts == 3
    casos += 1; falhas += not ok
print(f"casos={casos} falhas={falhas}")
