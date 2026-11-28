# Compromiso criptográfico

`HASHES.sha256` lista el SHA-256 de cada uno de los 31 archivos del commit `5329dc0`, la prueba tal como se publicó. El SHA-256 de ese archivo es la huella única:

```
35abb94f3ec3a5122b4a31a31711a6560aa6fcf00292b9a0cd555d1843366652
```

`HASHES.sha256.ots` es la prueba OpenTimestamps de esa huella. Se envió el 2026-11-28 a cuatro calendarios públicos, que la anclan en Bitcoin. Hasta que Bitcoin la confirme, `ots verify` la reporta como pendiente.

Verificación:

```
shasum -a 256 -c HASHES.sha256    # cada archivo coincide con lo publicado
ots verify HASHES.sha256.ots      # fecha anclada en Bitcoin (pip install opentimestamps-client)
```

**English.** `HASHES.sha256` holds the SHA-256 of every file in commit `5329dc0`; `HASHES.sha256.ots` timestamps it in Bitcoin through OpenTimestamps.
