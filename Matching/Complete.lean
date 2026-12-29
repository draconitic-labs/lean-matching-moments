module

public import Matching.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The complete case

Average over permutations of the row variables. The resulting double
alternating sum factors into a sum of products of determinants. For the
upper bound we can arrange for *both* determinants to be the same, so all
terms are nonnegative squares. This avoids any need to prove uniqueness
of a monomial that survives cancellation.
-/

@[expose] public section
noncomputable section
open Finset
namespace BipartiteRank

variable {N : ℕ}

def IsCompleteBipartite (E : Fin N → Fin N → Prop) : Prop := ∀ i j, E i j

section
variable {R : Type*} [CommRing R]

def moment (x y : Fin N → R) (d : ℕ) : R :=
  ∑ π : Perm N, ((Equiv.Perm.sign π : ℤ) : R) * (∑ i, x i * y (π i)) ^ d

def alternant (x : Fin N → R) (k : Fin N → ℕ) : R :=
  (Matrix.of fun i j ↦ x i ^ k j).det

private theorem permuted (x y : Fin N → R) (d : ℕ) (σ : Perm N) :
    (∑ τ : Perm N, ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) *
      (∑ i, x (σ i) * y (τ i)) ^ d) = moment x y d := by
  refine Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ fun τ ↦ ?_
  have h : (∑ i, x (σ i) * y (τ i)) = ∑ i, x i * y ((τ * σ⁻¹) i) := by
    rw [← (σ⁻¹ : _ ≃ _).sum_comp]
    simp
  simp only [h, Equiv.coe_mulRight, map_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul]
  rw [mul_comm (((Equiv.Perm.sign σ : ℤ) : R))]

/-- A finite algebraic form of the exponential determinant expansion. -/
theorem moment_identity (x y : Fin N → R) (d : ℕ) :
    (Fintype.card (Perm N) : R) * moment x y d =
      ∑ k ∈ piAntidiag (univ : Finset (Fin N)) d,
        (Nat.multinomial univ k : R) * alternant x k * alternant y k := by
  calc
    _ = ∑ _σ : Perm N, moment x y d := by simp
    _ = ∑ σ : Perm N, ∑ τ : Perm N,
        ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) *
        (∑ i, x (σ i) * y (τ i)) ^ d :=
      sum_congr rfl fun σ _ ↦ (permuted x y d σ).symm
    _ = _ := by
      simp_rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum,
        mul_pow, Finset.prod_mul_distrib]
      conv_lhs =>
        arg 2
        ext σ
        rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      simp only [alternant, Matrix.det_apply', Matrix.of_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro σ _
      apply sum_congr rfl
      intro τ _
      ac_rfl

end

theorem staircase_sum (n : ℕ) : (∑ i : Fin n, i.val) = n * (n - 1) / 2 := by
  simpa only [← Fin.sum_univ_eq_sum_range] using Finset.sum_range_id n

private theorem staircase_min (k : Fin N → ℕ) (hk : Function.Injective k) :
    N * (N - 1) / 2 ≤ ∑ i, k i := by
  let s := univ.image k
  have hs : s.card = N := by simp [s, card_image_of_injective _ hk]
  let u := s.orderEmbOfFin hs
  have hh : ∀ (i : ℕ) (hi : i < N), i ≤ u ⟨i,hi⟩ := by
    intro i
    induction i with
    | zero => exact fun _ ↦ Nat.zero_le _
    | succ i ih =>
      intro hi
      have hj := Nat.lt_of_succ_lt hi
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hj) (u.strictMono
        (show (⟨i,hj⟩ : Fin N) < ⟨i+1,hi⟩ from Nat.lt_succ_self _)))
  calc
    _ = ∑ i : Fin N, i.val := (staircase_sum N).symm
    _ ≤ ∑ i, u i := sum_le_sum fun i _ ↦ hh i.val i.isLt
    _ = ∑ j ∈ s, j := by
      simpa only [u, image_orderEmbOfFin_univ] using
        (sum_image (s := univ) (f := fun j : ℕ ↦ j) u.injective.injOn).symm
    _ = _ := sum_image hk.injOn

theorem moment_zero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (x y : Fin N → R) {d : ℕ} (hd : d < N * (N - 1) / 2) :
    moment x y d = 0 := by
  have hp : (Fintype.card (Perm N) : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  apply (mul_eq_zero.mp (show (Fintype.card (Perm N) : R) * moment x y d = 0 from ?_)).resolve_left hp
  rw [moment_identity]
  apply sum_eq_zero
  intro k hk
  have hi : ¬Function.Injective k :=
    fun h ↦ hd.not_ge ((staircase_min k h).trans_eq (mem_piAntidiag.mp hk).1)
  unfold Function.Injective at hi
  push Not at hi
  obtain ⟨i,j,hij,hne⟩ := hi
  have hz : alternant x k = 0 :=
    Matrix.det_zero_of_column_eq hne fun _ ↦ by simp [hij]
  rw [hz, mul_zero, zero_mul]

theorem moment_positive (x : Fin N → ℤ) (h : Function.Injective x) :
    0 < moment x x (N * (N - 1) / 2) := by
  let D := N * (N - 1) / 2
  have hD : (fun i : Fin N ↦ i.val) ∈ piAntidiag univ D :=
    mem_piAntidiag.mpr ⟨staircase_sum N, fun i _ ↦ mem_univ i⟩
  have hp : 0 < (Fintype.card (Perm N) : ℤ) := Nat.cast_pos.mpr Fintype.card_pos
  apply pos_of_mul_pos_right _ hp.le
  rw [moment_identity]
  apply sum_pos'
  · intro k _
    rw [mul_assoc]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _)
  · refine ⟨_, hD, ?_⟩
    have hn : alternant x (fun i ↦ i.val) ≠ 0 :=
      (Matrix.det_vandermonde_ne_zero_iff.mpr h)
    rw [mul_assoc]
    exact mul_pos (Nat.cast_pos.mpr (Nat.multinomial_pos _ _)) (mul_self_pos.mpr hn)

open MvPolynomial

/-- The complete graph attains the proposed bound for every size, including 0. -/
theorem rank_complete (E : Fin N → Fin N → Prop) [DecidableRel E]
    (hcomplete : IsCompleteBipartite E) :
    rank E = ((N * (N - 1) / 2 : ℕ) : ℕ∞) := by
  have hid (d : ℕ) : g E d = moment (fun i ↦ (X 0 : Poly) ^ i.val)
      (fun i : Fin N ↦ (X 1 : Poly) ^ i.val) d := by
    have hu : matchings E = univ := filter_true_of_mem fun _ _ i ↦ hcomplete i _
    simp only [g, hu, moment, f, zsmul_eq_mul]
  apply rank_eq_of_first
  · intro hz
    rw [hid] at hz
    have hh := congrArg (eval fun _ : Fin 2 ↦ (2 : ℤ)) hz
    have hi : Function.Injective (fun i : Fin N ↦ (2 : ℤ) ^ i.val) :=
      (pow_right_strictMono₀ (by decide : (1 : ℤ) < 2)).injective.comp Fin.val_injective
    apply (moment_positive _ hi).ne'
    simpa only [moment, map_sum, map_mul, map_intCast, map_pow, eval_X, map_zero] using hh
  · intro j hj
    rw [hid]
    exact moment_zero _ _ hj

end BipartiteRank
