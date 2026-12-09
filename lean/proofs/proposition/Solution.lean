import Target
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring

open Polynomial
open scoped BigOperators Matrix

private abbrev WeightVectors := ℕ → CiglerShiftWeights

private noncomputable def motzkinStep (upper boundary : CiglerShiftWeights) :
    Module.End CiglerShiftWeights WeightVectors where
  toFun v h :=
    (if h = 0 then 0 else v (h - 1)) + (if h = 0 then boundary else upper) * v h + v (h + 1)
  map_add' v w := by
    funext h
    by_cases hh : h = 0 <;> simp [hh, mul_add] <;> ring
  map_smul' a v := by
    funext h
    by_cases hh : h = 0 <;> simp [hh] <;> ring

private noncomputable def startVector : WeightVectors := fun h => if h = 0 then 1 else 0

private theorem motzkin_eq_pow (upper boundary : CiglerShiftWeights) (l : ℕ) :
    ciglerShiftMotzkin upper boundary l =
      (motzkinStep upper boundary ^ l) startVector := by
  induction l with
  | zero => rfl
  | succ l ih =>
    funext h
    rw [pow_succ']
    change _ = (motzkinStep upper boundary) ((motzkinStep upper boundary ^ l) startVector) h
    rw [← ih]
    rfl

private theorem motzkinStep_shift (t s : CiglerShiftWeights) :
    motzkinStep (t + s) s =
      motzkinStep t 0 + algebraMap CiglerShiftWeights (Module.End CiglerShiftWeights WeightVectors) s := by
  apply LinearMap.ext
  intro v
  funext h
  change (if h = 0 then 0 else v (h - 1)) +
      (if h = 0 then s else t + s) * v h + v (h + 1) =
    ((if h = 0 then 0 else v (h - 1)) +
      (if h = 0 then 0 else t) * v h + v (h + 1)) + s * v h
  split_ifs <;> ring

private noncomputable def moment (t : CiglerShiftWeights) (k : ℕ)
    (p : Polynomial CiglerShiftWeights) : CiglerShiftWeights :=
  ((aeval (motzkinStep t 0)) p) startVector k

private theorem moment_translated_power (t s : CiglerShiftWeights) (k l : ℕ) :
    moment t k ((X + C s) ^ l) = ciglerShiftMotzkin (t + s) s l k := by
  unfold moment
  rw [map_pow, map_add, aeval_X, aeval_C, ← motzkinStep_shift, motzkin_eq_pow]

private theorem translated_power_expansion (s : CiglerShiftWeights) {n : ℕ} (i : Fin n) :
    (X + C s) ^ (i : ℕ) =
      ∑ a : Fin n, C (((X + C s) ^ (i : ℕ)).coeff a) * X ^ (a : ℕ) := by
  let p : Polynomial CiglerShiftWeights := (X + C s) ^ (i : ℕ)
  have degree : p.natDegree < n := by
    dsimp only [p]
    rw [(monic_X_add_C s).natDegree_pow, natDegree_X_add_C, mul_one]
    exact i.isLt
  exact (as_sum_range_C_mul_X_pow' p degree).trans
    (Fin.sum_univ_eq_sum_range (fun a : ℕ => C (p.coeff a) * X ^ a) n).symm

private theorem shifted_hankel_det (t s : CiglerShiftWeights) (k n : ℕ) :
    (ciglerShiftHankel (t + s) s k n).det = (ciglerShiftHankel t 0 k n).det := by
  let P : Matrix (Fin n) (Fin n) CiglerShiftWeights :=
    Matrix.of fun i a => ((X + C s) ^ (i : ℕ)).coeff a
  have hP : P.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular P]
    · apply Finset.prod_eq_one
      intro i _
      change ((X + C s) ^ (i : ℕ)).coeff i = 1
      simp [coeff_X_add_C_pow]
    · intro i a ha
      change ((X + C s) ^ (i : ℕ)).coeff a = 0
      apply coeff_eq_zero_of_natDegree_lt
      rw [(monic_X_add_C s).natDegree_pow, natDegree_X_add_C, mul_one]
      exact ha
  have hMatrix : ciglerShiftHankel (t + s) s k n =
      P * ciglerShiftHankel t 0 k n * Pᵀ := by
    apply Matrix.ext
    intro i j
    calc
      ciglerShiftMotzkin (t + s) s (i.val + j.val) k =
          moment t k (((X + C s) ^ i.val) * ((X + C s) ^ j.val)) := by
        rw [← pow_add, moment_translated_power]
      _ = _ := by
        rw [translated_power_expansion s i, translated_power_expansion s j]
        simp only [moment, Finset.sum_mul, Finset.mul_sum, map_sum, map_mul, map_pow,
          aeval_C, aeval_X, LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply,
          Matrix.mul_apply, Matrix.transpose_apply, ciglerShiftHankel, Matrix.of_apply, P]
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        rw [motzkin_eq_pow, pow_add, Module.End.mul_apply]
        -- Each scalar in the basis change can be pulled through the transfer operator.
        simp only [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply,
          map_smul, Pi.smul_apply, smul_eq_mul]
        ring
  rw [hMatrix, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hP, one_mul, mul_one]

theorem wishpool_solution : wishpool_target_prop := by
  intro k n _
  exact shifted_hankel_det _ _ k n
