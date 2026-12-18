# A power-series reduction for the shifted binomial determinant

This is partial work on the first identity of Conjecture 13, equation (7.19). The case uses the exact entry conventions of the Lean4Human target. [Fixed edition](https://arxiv.org/pdf/2401.08481v1) · [Frozen statement](https://github.com/lean4human/L4H-20261214-162553-148D-ShiftedBinomialDeterminantProductWithStepThree/blob/fdff0979500b4419336c5389488c3e6ede76cbd9/lean/targets/proposition/Target.lean)

Put `t=1−z`. For shift `x` and row `i`, the entry in column `j` is the coefficient of `z^(3j)` in

```text
t^(2x−1) P_(i+x)(t+3/t),
P_0=2, P_1=X, P_(n+2)=X P_(n+1)−3 P_n.
```

Lean verifies the coefficient identity in `admittedEntry_alternant` and the Vandermonde determinant for evaluations of the polynomials starting at `P_0` in `unshifted_generating_determinant`. For each row independently, increasing the shift by one takes a second coefficient difference from the next row at the old shift. The upper-right entries vanish when `i<x≤j` and `i≤3(j−x)`. Beyond its finite initial segment, every row with `i≥x` is given by a fixed-degree binomial polynomial, together with the extra constant for `i=x=0`.

The application to equation (7.19) still requires a determinant relation after extracting every third coefficient. The coefficient difference in the shift relation also involves the two neighboring residue classes. The individual row identities do not give a closed recurrence for the determinant in the conjecture.

## Replay

Use the pinned Lean 4.35.0 and Mathlib environment. From the repository root, with the dependencies built, run

```sh
topic_root="$PWD"
paths="$(cd lean/environment && lake env printenv LEAN_PATH)"
cd "$topic_root/research/shifted-binomial-alternant"
export LEAN_PATH="$PWD:$paths"
for name in ShiftedRows ShiftTranslation ShiftedRowTail GeneratingAlternant AlternantDeterminant RowPowerSeries AlternantSeries FrozenEntries
do
  elan run leanprover/lean4:v4.35.0 lean --trust=0 -DwarningAsError=true -o "$name.olean" "$name.lean" || exit
done
```

The original research files in this directory are licensed under CC BY 4.0. [License](https://creativecommons.org/licenses/by/4.0/)
