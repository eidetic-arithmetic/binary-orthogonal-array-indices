# Proof map

[L] means a Lean proof. [C] marks background from the literature. [W] marks written exposition or a calculation performed outside Lean. The namespace is `ArrayIndices`.

## Statements and definitions

[L] [Paper.lean](Lean/ArrayIndices/Paper.lean) defines `indices n t` as the set of positive natural indices for which a multiplicity table exists on the subsets of `Fin n`. It defines `L n t` as the infimum of that set. Both sets used in the theorems have explicit members, and the least index is therefore attained.

[L] A word is its set of one bits. A [table](Lean/ArrayIndices/Walsh.lean) assigns an integer to each word. [IsOA](Lean/ArrayIndices/Arrays.lean) requires every entry to be nonnegative and every projection onto at most $t$ coordinates to have uniform counts. For a column set $S$ and a pattern represented by $u$, the exact condition is
$$2^{|S|}\sum_{x:\,x\cap S=u\cap S} f(x)=2^t\lambda.$$
The condition on smaller projections follows from the usual strength-$t$ definition by summing over completions.

| Result | Coverage and declarations | Proof |
| --- | --- | --- |
| Extension and restriction | [L] `extension`, `restriction`, `extended_even`, `reindex`, and `extension_indices` | [Extension](Lean/ArrayIndices/Extension.lean), [Paper](Lean/ArrayIndices/Paper.lean) |
| Walsh calculus | [L] `orthogonal`, `parseval`, `walsh_shift`, `product_identity`, `projected`, `IsOA.low`, and `of_low` | [Walsh](Lean/ArrayIndices/Walsh.lean), [Arrays](Lean/ArrayIndices/Arrays.lean) |
| Lemma 1 | [L] `moments`, `IsOA.congruence`, `IsOA.odd_lower`, and `IsOA.even_dvd` | [Arrays](Lean/ArrayIndices/Arrays.lean), [Parity](Lean/ArrayIndices/Parity.lean) |
| Equations (1) and (2) | [L] `Candidate.norm_sq`, `Candidate.neighbor`, `Candidate.budget16`, and `Candidate.budget17` | [Spectrum](Lean/ArrayIndices/Spectrum.lean), [Sixteen](Lean/ArrayIndices/Sixteen.lean), [Seventeen](Lean/ArrayIndices/Seventeen.lean) |
| Lemma 2 and equation (3) | [L] `walsh_face`, `variance`, `Candidate.face_bound`, and `Candidate.first_faces` | [Operators](Lean/ArrayIndices/Operators.lean), [Faces](Lean/ArrayIndices/Faces.lean) |
| Lemma 3 | [L] `no_pair`, `Candidate.tail_identity`, and `Candidate.tail_zero` | [Tail](Lean/ArrayIndices/Tail.lean) |
| Divided operator and final test | [L] `twice_divided` proves divisibility before using the quotient. `walsh_divided` and `Candidate.second_faces` give the final constraints. | [Operators](Lean/ArrayIndices/Operators.lean), [Faces](Lean/ArrayIndices/Faces.lean) |
| Seven even cases and odd indices | [L] `Candidate.lower16`, `Candidate.lower17`, `Candidate.odd17`, and `odd16` | [Sixteen](Lean/ArrayIndices/Sixteen.lean), [Seventeen](Lean/ArrayIndices/Seventeen.lean), [Paper](Lean/ArrayIndices/Paper.lean) |
| Upper constructions | [L] `code_oa`, `upper15`, and `upper16` prove uniformity by computing the character support. | [Construction](Lean/ArrayIndices/Construction.lean) |
| Theorem A | [L] `theorem_A` proves both minima are 32. | [Paper](Lean/ArrayIndices/Paper.lean) |
| Theorem B | [L] `theorem_B` proves the two-sided bound, equality of minima, and evenness. `odd16` and `extension_indices` give the stronger restriction on all odd indices. | [Paper](Lean/ArrayIndices/Paper.lean) |

## Normalizations

The library uses the sum `walsh f A`, equal to $512c_A$, so `energy f w` is $512^2Y_w$. The defect is $\sum f(f-1)=4D$ on the extended table. `Candidate` combines strength nine with the support restriction obtained from the extension. The proof uses `of_array` to construct a candidate from **every** strength-eight array. Restriction covers arbitrary strength-nine inputs.

The equivalent parity calculation in Lean fixes zero bits in place of one bits. On every relevant even weight the global sign is unchanged. Integer rounding uses $(g-k)(g-k-1)\ge0$ for any integer $k$. Substituting the floor of a face mean gives the displayed variance bound after dividing by the squared cube size.

[C] The comparisons with prior tables and methods are bibliographic. [W] The Python script is a second calculation of the table and upper constructions. It supplies no premises to Lean. [Audit.lean](Lean/Audit.lean) checks all 78 public theorems. Each dependency in [its output](Lean/AXIOM-AUDIT.txt) is one of `propext`, `Classical.choice`, and `Quot.sound`.
