# Conjetura de Luschny (OEIS A402435), demostrada y verificada en Lean

**English.** Proof that a(n) = n + 1 - v₂(A386381(n)) for all n ≥ 1, as conjectured by Peter Luschny in OEIS A402435, with a complete Lean 4 + Mathlib formalization. Main theorem: `LuschnyConcrete.oeis_statement` (axioms: propext, Classical.choice, Quot.sound).

- Prueba en texto: [demostracion.md](demostracion.md). Mapa de módulos Lean: [ESTADO-LEAN.md](ESTADO-LEAN.md).
- Teorema general: `LuschnyChain.luschny`, para todo triángulo que cumpla las cuatro reglas. Sin hipótesis: `LuschnyConcrete.luschny_concrete` y `LuschnyConcrete.oeis_statement`.

Reproducción (Lean 4.36.0 vía elan, Python 3):

```
lake exe cache get
./verificar.sh
```
