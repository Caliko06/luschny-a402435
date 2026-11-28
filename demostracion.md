# Demostración de la conjetura de Luschny, A402435

El triángulo parte de \(T(0,0)=1\). Para \(n\ge1\), se fijan \(T(n,0)=0\), \(T(n,1)=b(n-1)\), donde \(b(j)=T(j,j)\). Para \(2\le k\le n\) rige
\[
 T(n,k)=T(n,k-1)+(n-2)T(n-1,n-k).
\]
Sea \(s_2(m)\) el número de unos en la expansión binaria. La conjetura afirma que \(v_2(b(n))=n+1-a(n)\) para todo \(n\ge1\). Para \(n\) impar se define \(a(n)=1+s_2(n)\). Para \(n\equiv0,2,4,6,8,10,12,14\pmod{16}\), los valores de \(a(n)\) son respectivamente \(3,3,2,0,3,3,2,1\).

Demostraremos las dos afirmaciones siguientes.

1. Si \(m\) es par, \(b(m+1)/m!\) es una unidad de \(\mathbb Z_{(2)}\).
2. Para \(k\ge0\), el entero \(z_k=b(2k+2)/2^{2k}\) tiene, módulo 16, la siguiente tabla periódica desde \(k=0\):
   \[
   (1,2,8,7,9,10,12,7,9,2,8,7,9,10,12,15).
   \]

Aquí \(\mathbb Z_{(2)}\) es el anillo de racionales con denominador impar. Todas las series de la prueba son formales sobre \(\mathbb Q\).

## 1. Del triángulo a una ecuación diferencial

Para \(0\le i\le r\) pongamos \(p_r(i)=T(r+2,i+1)/r!\). La última entrada de cada fila de índice al menos 2 repite la penúltima, porque el último incremento es cero. Así,
\[
 p_r(0)=\frac{b(r+1)}{r!},\qquad
 p_r(r)=\frac{b(r+2)}{r!},\qquad
 p_r(i+1)-p_r(i)=p_{r-1}(r-1-i)\quad(0\le i<r).
\]
Sea
\[
 H(x,y)=\sum_{i,j\ge0} p_{i+j}(i)\frac{x^iy^j}{i!j!},\qquad
 U(z)=H(0,z),\quad C(z)=H(z,0).
\]
La diferencia anterior da \((\partial_x-\partial_y)H(x,y)=H(y,x)\). Para \(h(s)=H(s,z-s)\) se obtiene \(h'(s)=h(z-s)\), de modo que \(h''=-h\), \(h(0)=U(z)\), \(h'(0)=C(z)\). Evaluar \(h(s)=U(z)\cos s+C(z)\sin s\) en \(s=z\) da \(C=(\sec+\tan)U\).

Por los extremos de las filas,
\[
 U(x)=\sum_{j\ge0}\frac{b(j+1)}{(j!)^2}x^j,\qquad
 C(x)=\sum_{j\ge0}\frac{b(j+2)}{(j!)^2}x^j=LU(x),\qquad
 Lf=(xf')'.
\]
En particular, \(\cos x\,LU=(1+\sin x)U\).

**En Lean:** `LuschnyBridge.series_identity` (LuschnyLink1.lean) deduce esta identidad de las cuatro reglas del triángulo.

## 2. Eliminar la parte que produce la cancelación

Sean \(F\) la parte par y \(G\) la parte impar de \(U\). El operador \(L\) invierte la paridad. Al separar la última ecuación,
\[
 F=\cos x\,LG-\sin x\,G,\qquad LF=\sin x\,LG+\cos x\,G .
\]
La segunda igualdad se obtiene sustituyendo la primera en \(\cos x\,LF=G+\sin x\,F\). Aplicando \(L\) a la primera y usando \(L(fg)=fLg+gLf+2xf'g'\), queda
\[
 L^2G=xLG+2xG'+2G+\tan x\bigl(2x(LG)'+3LG-xG\bigr). \tag{1}
\]

Para \(q\ge1\) impar sea \(d_q=b(q+1)/2^{q-1}\), de modo que \(d_{2k+1}=z_k\). Denotemos por \(t_j=[x^j]\tan x\) y por \((q)_{j}=q(q-1)\cdots(q-j+1)\) el factorial descendente. La ecuación (1) da
\[
 d_{q+2}=A_0(q)d_q+\sum_{h=1}^{(q-1)/2} A_h(q)d_{q-2h}, \tag{2}
\]
donde
\[
 A_0(q)=\frac{(q+1)(q^2+1)}{2},\qquad
 A_h(q)=\frac{(q)_{2h}^2}{2^{2h+2}}
       \bigl((2r+1)r^2t_{2h+1}-t_{2h-1}\bigr),\quad r=q-2h .
\]
En detalle, se multiplica el coeficiente de \(x^q\) en (1) por \((q!)^2/2^{q+1}\). En el lado izquierdo \(L^2x^{q+2}=(q+2)^2(q+1)^2x^q\). El monomio de grado \(q\) de \(G\) aporta, en el derecho, el factor \([q^2+2q+2+(2q+1)q^2]/4=A_0(q)\). Para cada grado anterior \(r=q-2h\) contribuyen exactamente \(t_{2h+1}\) y \(t_{2h-1}\).

**En Lean:** `LuschnyGlue.glue` da (1) a partir de la identidad anterior. `LuschnyLink2.link2` y `LuschnyInstance.sum_convert` dan (2). `LuschnySeamD.d_odd` identifica el coeficiente normalizado de \(G\) con \(d_{2i+1}=b(2i+2)/4^i\).

## 3. Cuatro coeficientes controlan todos los índices pares

Todos los \(t_j\) pertenecen a \(\mathbb Z_{(2)}\). En efecto, \((\tan x)'=1+\tan^2 x\) calcula cada coeficiente de grado impar dividiendo entre ese mismo entero impar. En particular,
\[
 t_1=1,\qquad t_3=1/3,\qquad t_5=2/15,\qquad t_7=17/315 .
\]
En \((q)_{2h}\) aparecen \(h\) números pares cuyas mitades son consecutivas. Su producto es múltiplo de \(2^h h!\). Por tanto,
\[
 v_2(A_h(q))\ge 2v_2(h!)-2 .
\]
Para \(h=2,3\) esto da integralidad en \(\mathbb Z_{(2)}\). Para \(h\ge4\) da \(A_h(q)\in16\mathbb Z_{(2)}\). Para \(h=1\) el paréntesis es \(((2r+1)r^2-3)/3\), múltiplo de 4 porque \(r\) es impar. Esto compensa el posible denominador restante. Así, (2) y \(d_1=1\) prueban por inducción que todos los \(d_q\) pertenecen a \(\mathbb Z_{(2)}\). Como sus denominadores originales son potencias de dos, son enteros. Ahora sí se puede truncar (2) módulo 16 a \(h\le3\).

Justifiquemos que bastan 16 comprobaciones. Escribamos \(q=2k+1\). El coeficiente \(A_0=(k+1)(q^2+1)\) es polinómico en \(k\), y
\[
 A_1=q^2 k^2(4k^3-5k^2+2k-1)/3 .
\]
Ambos tienen período 16 módulo 16. Para \(h=2,3\), la parte exterior al paréntesis de \(A_h\) es
\[
 \left(\prod_{j=0}^{h-1}(2k+1-2j)\right)^2
 \left(\frac{(k)_h}{2}\right)^2.
\]
El primer factor y el paréntesis de \(A_h\) son polinomios en \(k\) sobre \(\mathbb Z_{(2)}\). El entero \((k)_h/2\) cambia por un múltiplo de 8 al sustituir \(k\) por \(k+16\), por lo que su cuadrado conserva el residuo módulo 16. Esto da la periodicidad de los cuatro coeficientes. Para \(0\le k<h\), el factorial descendente de la fórmula de \(A_h\) se anula y se puede usar cualquier valor en la posición de índice negativo.

Sea \(R\) la tabla de 16 residuos al inicio de la prueba, con índices cíclicos. Esta es la sustitución en la recurrencia de cuatro términos. La última columna es \(\sum_{h=0}^3 A_h(2k+1) R_{k-h}\pmod{16}\).

| \(k\) | \(A_0\) | \(A_1\) | \(A_2\) | \(A_3\) | Suma |
|---:|---:|---:|---:|---:|---:|
|0|2|0|0|0|2|
|1|4|0|0|0|8|
|2|14|4|15|0|7|
|3|8|12|7|3|9|
|4|10|0|12|0|10|
|5|12|0|12|12|12|
|6|6|4|15|0|7|
|7|0|12|7|11|9|
|8|2|0|0|0|2|
|9|4|0|0|0|8|
|10|14|4|7|0|7|
|11|8|12|15|11|9|
|12|10|0|12|0|10|
|13|12|0|12|12|12|
|14|6|4|7|0|15|
|15|0|12|15|3|1|

La suma es \(R_{k+1}\) en las 16 filas. Por periodicidad y por inducción desde \(z_0=d_1=1\), resulta \(z_k\equiv R_{k\bmod16}\pmod{16}\) para todo \(k\ge0\). La tabla carece de ceros. Para \(n\equiv0,2,4,6,8,10,12,14\pmod{16}\), las valuaciones de \(b(n)/2^{n-2}\) son, respectivamente, \((0,0,1,3,0,0,1,2)\). Sumando \(n-2\) obtenemos \(n+1-a(n)\).

**En Lean:** `LuschnyInstance.tan_facts` da los cuatro \(t_j\) y su integralidad. Para \(h\ge4\), Lean acota la cola con `LuschnySeams.htail`, \(2^{2h+6}\mid((q)_{2h})^2\), que lleva a la misma conclusión \(A_h\in16\mathbb Z_{(2)}\) que la cota \(2v_2(h!)-2\). `LuschnyIntegral.integral` prueba \(4^k\mid b(2k+2)\). `LuschnyInitial.initial_values` calcula \(b(2),b(4),b(6),b(8)\) desde las reglas. `LuschnyLink3.link3` y `Luschny.unique_residues` dan la tabla módulo 16. `LuschnyChain.even_chain` reúne la sección.

En los términos de la suma de fila de la pregunta, para todo \(n\ge2\) par la cancelación queda determinada por
\[
 (n-2)\sum_{j=0}^{n-1}T(n-1,j)
 \equiv(n-3)b(n-1)+2^{n-2}R_{(n/2-1)\bmod16}\pmod{2^{n+2}}.
\]

## 4. Los índices impares

Para \(m\) par, multiplicamos \([x^m]F=[x^m](\cos x\,LG-\sin x\,G)\) por \(m!\). En el producto con el coseno, el factor procedente de \(LG\) en grado \(s\) par es
\[
 s![x^s]LG=\frac{b(s+2)}{s!}=\frac{2^s}{s!}\,d_{s+1}.
\]
Para \(s>0\) su valuación es al menos \(s_2(s)\ge1\), por la fórmula \(v_2(s!)=s-s_2(s)\). Para \(s=0\) es 1 y el término del coseno es \((-1)^{m/2}\). Los factores binomiales de la multiplicación son enteros.

En el producto con el seno, para \(r\) impar el factor \(r![x^r]G=2^{r-1}d_r/r!\) pertenece a \(\mathbb Z_{(2)}\), pues \(r-1-v_2(r!)=s_2(r)-1\ge0\). Su coeficiente binomial \(\binom mr\) es par porque \(r\binom mr=m\binom{m-1}{r-1}\). Así,
\[
 \frac{b(m+1)}{m!}=m![x^m]F\equiv1\pmod 2 .
\]
Para \(n=m+1\) impar se cumple \(s_2(n)=s_2(m)+1\). Concluimos \(v_2(b(n))=v_2(m!)=n-s_2(n)=n+1-a(n)\). Esto incluye \(n=1\) y termina la demostración.

**En Lean:** `LuschnyOdd.odd_case` (LuschnyOddLink.lean) da la valuación impar a partir de \(4^s\mid b(2s+2)\). `LuschnySeams.diag_pos` prueba \(b(n)>0\). `LuschnyFinal.luschny_from_links` junta ambos casos con la definición de \(a(n)\).

## Fuentes y reproducción

La ficha de la OEIS atribuye la conjetura a Peter Luschny y especifica la función \(a(n)\). [A402435](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A402/A402435.seq)

El teorema de propagación en Lean da \(b(n+d)\equiv b(d+1)b(n)\pmod d\) para \(n,d>0\). Su periodicidad opera a módulo fijo sobre la diagonal original. Aquí el módulo necesario antes de normalizar crece con \(n\). La ecuación (1) obtiene el control adicional directamente de la diferencia reflejada. [Polinomios de fila y propagación de divisores](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Arith/Congruence/ReflectedRows/KurkovWeightedEntringerDivisibility.html)

Ejecuta `python3 verificar.py` para reproducir la tabla de 16 filas con aritmética racional exacta. El mismo programa contrasta la predicción con las primeras 64 filas del triángulo original.

La conjetura completa está certificada en Lean 4.36.0 con Mathlib `fc4f59e`. `LuschnyChain.luschny` la prueba para todo triángulo que cumpla las cuatro reglas. `LuschnyConcrete.luschny_concrete` la prueba sin hipótesis para el triángulo `tri` definido en Lean, cuya diagonal es A386381. Ambos dependen solo de los axiomas `propext`, `Classical.choice` y `Quot.sound`, sin `sorryAx`. Ejecuta `./verificar.sh` para reproducirlo (usa `MATHLIB_DIR` si Mathlib está en otra ruta). Se reprodujo en dos máquinas, cada una con su propio Mathlib. Las interfaces de cada módulo están en [ESTADO-LEAN.md](ESTADO-LEAN.md).
