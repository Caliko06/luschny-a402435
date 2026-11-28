"""Auditoría independiente de demostracion.md contra el triángulo crudo (aritmética exacta)."""
from fractions import Fraction as Fr
from math import factorial as f, comb, prod

N = 90
T = {(0, 0): 1}
for n in range(1, N + 1):
    T[(n, 0)] = 0
    T[(n, 1)] = T[(n - 1, n - 1)]
    for k in range(2, n + 1):
        T[(n, k)] = T[(n, k - 1)] + (n - 2) * T[(n - 1, n - k)]
b = lambda n: T[(n, n)]

# Sección 1: reglas de p_r y cos·LU = (1+sin)U.
p = lambda r, i: Fr(T[(r + 2, i + 1)], f(r))
s1 = all(p(r, r) == Fr(b(r + 2), f(r)) for r in range(N - 2)) and all(
    p(r, i + 1) - p(r, i) == p(r - 1, r - 1 - i) for r in range(1, N - 2) for i in range(r))
M = N - 3
U = [Fr(b(j + 1), f(j) ** 2) for j in range(M)]
C = [Fr(b(j + 2), f(j) ** 2) for j in range(M)]
cos = [Fr((-1) ** (j // 2), f(j)) if j % 2 == 0 else Fr(0) for j in range(M)]
sin = [Fr((-1) ** (j // 2), f(j)) if j % 2 else Fr(0) for j in range(M)]
mul = lambda A, B, n: sum(A[i] * B[n - i] for i in range(n + 1))
s1b = all(mul(cos, C, n) == U[n] + mul(sin, U, n) for n in range(M))

# Sección 2: recurrencia (2) exacta, con todos los coeficientes de la tangente.
t = [Fr(0)] * (N + 5)
for n in range(N + 4):
    t[n + 1] = ((1 if n == 0 else 0) + sum(t[i] * t[n - i] for i in range(n + 1))) / (n + 1)
d = {q: Fr(b(q + 1), 2 ** (q - 1)) for q in range(1, N, 2)}
def rhs(q):
    s = Fr((q + 1) * (q * q + 1), 2) * d[q]
    for h in range(1, (q - 1) // 2 + 1):
        r = q - 2 * h
        s += Fr(prod(q - i for i in range(2 * h)) ** 2, 2 ** (2 * h + 2)) * (
            (2 * r + 1) * r * r * t[2 * h + 1] - t[2 * h - 1]) * d[r]
    return s
s2 = all(rhs(q) == d[q + 2] for q in range(1, N - 2, 2))

# Sección 4: b(m+1)/m! unidad 2-ádica, y la identidad ht de LuschnyOdd (parte imaginaria de Boustro en n=2r).
s4 = all(Fr(b(m + 1), f(m)).numerator % 2 and Fr(b(m + 1), f(m)).denominator % 2 for m in range(0, N, 2))
ht = all(Fr(b(2 * r + 1), f(2 * r)) == sum(
    Fr((-1) ** (r - s)) * (comb(2 * r, 2 * s) + Fr(comb(2 * r, 2 * s + 1), 2 * s + 1)) * Fr(b(2 * s + 2), f(2 * s))
    for s in range(r + 1)) for r in range(N // 2 - 1))

v2 = lambda x: (x & -x).bit_length() - 1
a = lambda n: 1 + bin(n).count("1") if n & 1 else {0: 3, 2: 3, 8: 3, 10: 3, 4: 2, 12: 2, 6: 0, 14: 1}[n & 15]
conj = all(v2(b(n)) == n + 1 - a(n) for n in range(1, N + 1))

for nombre, ok in [("sec1 reglas p_r", s1), ("sec1 cos·LU=(1+sin)U", s1b), ("sec2 recurrencia (2)", s2),
                   ("sec4 unidad 2-ádica", s4), ("sec4 identidad ht", ht), (f"conjetura n=1..{N}", conj)]:
    print(f"{nombre}: {ok}")
    assert ok
