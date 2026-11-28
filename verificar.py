"""Certificado finito de la recurrencia par de A402435. Python 3.8+."""
from fractions import Fraction
from math import prod

# z[k] = b(2k+2)/2^(2k), módulo 16.
Z = (1, 2, 8, 7, 9, 10, 12, 7, 9, 2, 8, 7, 9, 10, 12, 15)
TAN = {1: Fraction(1), 3: Fraction(1, 3),
       5: Fraction(2, 15), 7: Fraction(17, 315)}


def coeficientes(k):
    q = 2*k + 1
    yield Fraction((q + 1)*(q*q + 1), 2)
    for h in (1, 2, 3):
        r = q - 2*h
        factor = prod(q - i for i in range(2*h))
        yield (Fraction(factor**2, 2**(2*h + 2))
               * ((2*r + 1)*r*r*TAN[2*h + 1] - TAN[2*h - 1]))


def residuo(x):
    assert x.denominator % 2 == 1
    return x.numerator * pow(x.denominator, -1, 16) % 16


def verificar():
    for k in range(16):
        a = tuple(residuo(x) for x in coeficientes(k))
        siguiente = sum(c * Z[(k-h) % 16] for h, c in enumerate(a)) % 16
        assert siguiente == Z[(k+1) % 16]
        print(k, *a, siguiente)

    # Contraste independiente con T usando enteros exactos.
    fila = [1]
    for n in range(1, 65):
        nueva = [0, fila[-1]]
        for j in range(2, n+1):
            nueva.append(nueva[-1] + (n-2)*fila[n-j])
        fila = nueva
        if n % 2 == 0:
            cociente, resto = divmod(fila[-1], 1 << (n-2))
            assert resto == 0 and cociente % 16 == Z[(n//2-1) % 16]
        else:
            v = (fila[-1] & -fila[-1]).bit_length() - 1
            assert v == n - bin(n).count("1")


if __name__ == "__main__":
    verificar()
