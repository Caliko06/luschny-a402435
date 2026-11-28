# Estado de la certificación formal

**2026-11-28: certificación de punta a punta cerrada.** `LuschnyConcrete.luschny_concrete` lo da sin hipótesis para el `tri` definido en Lean. `LuschnyChain.luschny` prueba ∀ n ≥ 1, v₂(T n n) = n + 1 - a n desde las cuatro reglas del triángulo, solo con los axiomas estándar. Se construye con `./construir.sh` (o `./verificar.sh`). Las secciones de abajo describen los bloques originales; los enlaces que marcan como pendientes ya están cerrados en LuschnyLink1..3, LuschnyOddLink, LuschnyGlue, LuschnyInstance, LuschnyIntegral, LuschnyInitial, LuschnySeams, LuschnySeamD, LuschnyFinal, LuschnyChain y LuschnyConcrete.

La demostración matemática está en [demostracion.md](demostracion.md). Este archivo describe las interfaces de los teoremas Lean para una sesión que quiera auditarla o terminar la formalización integral.

## Reproducción

Desde esta carpeta, ejecuta `./verificar.sh`. El script corre el certificado racional de las 16 transiciones, contrasta 64 filas literales con enteros y procesa los archivos Lean. Obtén Mathlib con `lake exe cache get` en esta carpeta, o apunta `MATHLIB_DIR` a otro proyecto Lake con Lean 4.36.0 y Mathlib en la revisión `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Los certificados `LuschnyTail.lean` y `LuschnyEvenCert.lean` también se pueden verificar por separado con la biblioteca estándar.

## Resultados que comprueba el kernel

| Archivo | Teorema | Entrada y conclusión |
|---|---|---|
| [LuschnyBoustro.lean](LuschnyBoustro.lean) | `diagonal_ode_coefficients` | Las tres reglas de las filas positivas de T implican una identidad binomial compleja para cada grado n. Al separar partes reales e imaginarias se obtiene la identidad exponencial de los extremos. La prueba formal empieza en el triángulo. |
| [LuschnySeries.lean](LuschnySeries.lean) | `convolution_from_split` | Para series formales racionales, las dos ecuaciones de paridad para F y G implican la convolución de coeficientes anterior al reagrupamiento de (2). Usa las series de seno y coseno de Mathlib. |
| [LuschnySeries.lean](LuschnySeries.lean) | `actual_tangent_integral`, `tangent_first_odd` | Los coeficientes de la tangente tienen norma 2-ádica a lo sumo uno, sus grados pares se anulan y los grados 1, 3, 5, 7 tienen los cuatro valores de la demostración. |
| [LuschnySeries.lean](LuschnySeries.lean) | `normalize_lag` | Verifica el factor exacto de factorial descendente y potencia de dos que multiplica cada par de coeficientes de la tangente. |
| [LuschnyTail.lean](LuschnyTail.lean) | `squared_falling_tail` | Para todo h ≥ 4, q ≥ 2h, la potencia 2^(2h+6) divide el cuadrado de los 2h factores consecutivos. El archivo expresa el producto en orden creciente. |
| [LuschnyEvenCert.lean](LuschnyEvenCert.lean) | `triangle_initial`, `universal_certificate`, `unique_residues` | Calcula los cuatro estados iniciales directamente de T. Prueba para todo índice la congruencia de la tabla y la unicidad para las sucesiones enteras que satisfacen la transición truncada. |
| [LuschnyOdd.lean](LuschnyOdd.lean) | `odd_valuation_of_transform` | Desde b(2)=1, la divisibilidad de los índices pares y la suma racional explícita que representa el coeficiente de cos·LG − sin·G, obtiene la valuación impar por la fórmula de Legendre. |

## Enlaces para la formalización integral

1. La transformada en `LuschnyBoustro` usa números complejos y coeficientes exponenciales. Transportar su identidad binomial a la igualdad de series racionales para U. Cuidado con los dos factores factoriales de los coeficientes ordinarios de U.
2. Para la recurrencia par, reindexar la suma antidiagonal de `convolution_from_split` por r=q−2h y juntar los dos coeficientes de la tangente de grados 2h±1. `normalize_lag` verifica el factor común. El caso h=0 incluye además la parte exterior al producto con la tangente.
3. Unir la integralidad 2-ádica de los coeficientes, la divisibilidad de la cola y los casos h=1,2,3 para demostrar que la sucesión real del triángulo cumple la hipótesis `step` de `unique_residues`. Ese teorema trabaja con enteros y usa el multiplicador 80640 y el módulo 4096.
4. Vincular la identidad de paridad con la suma de `odd_valuation_of_transform` y reunir las dos paridades en un único enunciado con la función a de la OEIS. Los pasos matemáticos correspondientes están en las secciones 2, 3 y 4 de la demostración.

## Qué auditar primero

Recalcula a mano el coeficiente de grado q de la ecuación (1). Antes de normalizar, el término de grado r=q−2h de G entra con el factor (2r+1)r²·t(2h+1)−t(2h−1) para h ≥ 1. Después de normalizar, el denominador adicional es exactamente 2^(2h+2). Ese paso conecta el análisis de series con la tabla. La comprobación por fuerza bruta hasta 1000 pertenece al contexto aportado y no es una premisa de la prueba.
