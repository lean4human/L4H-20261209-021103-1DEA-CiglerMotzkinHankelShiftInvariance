import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-- The two unrestricted weight parameters of Cigler's equation (2.4). -/
abbrev CiglerShiftWeights := MvPolynomial (Fin 2) ℤ

/-- The weight sum of nonnegative Motzkin paths from height zero to height `height`.
The horizontal weights are `boundary` at height zero and `upper` above it. -/
noncomputable def ciglerShiftMotzkin (upper boundary : CiglerShiftWeights) :
    ℕ → ℕ → CiglerShiftWeights
  | 0, height => if height = 0 then 1 else 0
  | length + 1, height =>
    (if height = 0 then 0 else ciglerShiftMotzkin upper boundary length (height - 1)) +
      (if height = 0 then boundary else upper) * ciglerShiftMotzkin upper boundary length height +
      ciglerShiftMotzkin upper boundary length (height + 1)

/-- The unshifted Hankel matrix of the `height`-th Motzkin column. -/
noncomputable def ciglerShiftHankel (upper boundary : CiglerShiftWeights) (height size : ℕ) :
    Matrix (Fin size) (Fin size) CiglerShiftWeights :=
  Matrix.of fun i j => ciglerShiftMotzkin upper boundary (i.val + j.val) height

/-- Johann Cigler, arXiv:2204.09910v4, §2, Conjecture 2.2, equation (2.4). -/
def wishpool_target_prop : Prop :=
  let t : CiglerShiftWeights := MvPolynomial.X 0
  let s : CiglerShiftWeights := MvPolynomial.X 1
  ∀ k n : ℕ, 0 < k →
    (ciglerShiftHankel (t + s) s k n).det = (ciglerShiftHankel t 0 k n).det
