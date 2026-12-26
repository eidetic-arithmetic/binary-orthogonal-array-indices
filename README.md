# Minimum indices of binary orthogonal arrays

[Four-page paper](paper.pdf) · [LaTeX](paper.tex) · [Lean theorems](Lean/ArrayIndices/Paper.lean) · [Proof map](PROOF-AUDIT.md) · [Independent checks](verify.py)

How many binary rows are needed so that every selection of eight columns shows every eight-bit word equally often? With 15 columns the answer is **8192**, even if repeated rows are allowed. With 16 columns at least **12288** rows are necessary.

The index is the number of times each pattern occurs in any projection onto the specified number of columns. Write $L(m,t)$ for its least positive value at $m$ columns and strength $t$.

| Columns | Strength | Minimum index | Minimum row count |
| --- | --- | --- | --- |
| 15 | 8 | 32 | 8192 |
| 16 | 9 | 32 | 16384 |
| 16 | 8 | 48–64 | 12288–16384 |
| 17 | 9 | 48–64 | 24576–32768 |

The two minima in the last two rows are equal **as indices**. They are even. The possibilities left are 48, 50, 52, 54, 56, 58, 60, 62, and 64. Existence at index 48 remains unresolved here.

## The argument

[Table 1 of Boyvalenkov, Marinova, and Stoyanova](https://arxiv.org/pdf/1604.06117v1#page=13) gives the earlier intervals 26–32 and 39–64. The proof combines three constraints on the same table of row multiplicities.

1. An integer sum over a face of the cube has a minimum variance determined by the fractional part of its mean. Combining many such tests bounds the number of equal row pairs.
2. That bound forces certain Walsh coefficients to vanish through the identity $f^2-f=2\binom f2$.
3. An integer matrix obtained by dividing a quadratic polynomial in cube adjacency by two then excludes the remaining cases. At index 44, one inequality gives $3Y_{14}\le270$ and the other gives $3Y_{14}\ge272$.

The upper bounds use two parity equations. The paper credits the classical spectral methods and the polynomial adjacency work of [Krotov, Özbudak, and Potapov](https://arxiv.org/abs/2411.16559v3).

## Verification

The Lean 4.36.0 and Mathlib v4.36.0 library proves both theorems from [projection counts](Lean/ArrayIndices/Arrays.lean). It includes extension, restriction, the lower bounds with multiplicities, and explicit upper constructions. The [axiom audit](Lean/AXIOM-AUDIT.txt) uses only standard Lean axioms. The proof requires no numerical solver or unproved mathematical input.

Use Python 3.10 or later, Bash, [elan](https://github.com/leanprover/elan), and TeX with latexmk and the packages in [paper.tex](paper.tex). The Python calculation can be run on its own.

```sh
python3 -B verify.py
(cd Lean && lake exe cache get)
bash verify.sh
```

The Python script recomputes the seven numerical exclusions and takes the exact Walsh transforms of the constructed arrays and their extensions. The shell script also checks file hashes, rebuilds the paper in `.build/`, builds the library, compares its axiom output, and replays each proof module.

## Credit and licensing

Jason Gray. Assisted by OpenAI Astra and Anthropic Claude.

The [MIT license](LICENSE) covers the code. The manuscript and PDF use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## Additional dated drafts — 26 December 2026

- [Shared columns at binary index 48](research-drafts/shared-columns-index-48/README.md): dated research manuscript, exact source and checker material with explicit verification scope.
