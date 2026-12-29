module

public import Matching.Cofactor

/-!
# A certificate from a single X coefficient
-/

@[expose] public section
noncomputable section
namespace BipartiteRank.Front

open Finset Polynomial

open Layers Layers.Plan

variable {n : ℕ}

variable (E : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel E]

/-- At the specified weight W, at most one assignment survives in each
cofactor. A common witness for all columns need not have common total degree. -/
structure Slice (y : ℚ) (M W : ℕ) (u : Fin (n+1) → Fin n → ℕ) : Prop where
  bound : ∀ j, total (u j) ≤ M
  only : ∀ j k, cost k = W → co E y j k ≠ 0 → k = u j
  hit : ∃ j, cost (u j) = W ∧ co E y j (u j) ≠ 0

def partTerm (y : ℚ) (W : ℕ) (j : Fin (n+1)) (k : Fin (n+1) → ℕ) : ℚ :=
  if cost (restP k) = W then
    Nat.multinomial univ k * co E y j (restP k) * (y ^ j.val) ^ k 0 else 0

theorem zero_parts {r : ℕ} (hg : g E r = 0) (y : ℚ) (W : ℕ) :
    ∑ j, ∑ k ∈ piAntidiag univ r, partTerm E y W j k = 0 := by
  let u : Fin 2 → Polynomial ℚ := fun i ↦ if i = 0 then X else C y
  have h0 := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom _) u) hg
  have hv : signed E (X : Polynomial ℚ) (C y) r = 0 := by
    rw [g_signed] at h0
    simpa only [signed,map_sum,map_mul,map_intCast,map_pow,MvPolynomial.eval₂Hom_X',
      show u 0 = X by rfl,show u 1 = C y by rfl,map_zero] using h0
  have hh := congrArg (fun p : Polynomial ℚ ↦ p.coeff W) hv
  simp only [expansion,finsetSum_coeff,coeff_zero] at hh
  rw [sum_comm]
  apply Eq.trans _ hh
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mapped_det,← map_natCast (Polynomial.C : ℚ →+* Polynomial ℚ),
    ← map_mul,coeff_C_mul_X_pow,cost_rest,split_row]
  by_cases h : cost (restP k) = W
  · simp only [partTerm, ite_eq_left h, ite_eq_left h.symm, mul_sum,mul_assoc]
  · simp [partTerm, h, Ne.symm h]

def amplitude (y : ℚ) (W : ℕ) (j : Fin (n+1)) (m : Fin n → ℕ) : ℚ :=
  if cost m = W then
    Nat.multinomial univ m * co E y j m / (y^j.val)^(total m) else 0

variable {E} {M W : ℕ} {u : Fin (n+1) → Fin n → ℕ} {y : ℚ}

theorem Slice.eval (h : Slice E y M W u) (hy : 0 < y)
    {r : ℕ} (hr : M ≤ r) (j : Fin (n+1)) :
    ∑ k ∈ piAntidiag univ r, partTerm E y W j k =
      amplitude E y W j (u j) * (y^j.val)^r * (r.choose (total (u j)) : ℚ) := by
  let s := r - total (u j)
  have hs : s + total (u j) = r := Nat.sub_add_cancel ((h.bound j).trans hr)
  have hm : join s (u j) ∈ piAntidiag univ r :=
    mem_piAntidiag.mpr ⟨(total_join _ _).trans hs,fun i _ ↦ mem_univ _⟩
  rw [sum_eq_single_of_mem _ hm]
  · rw [partTerm, join_zero, rest_join, amplitude, multi_join]
    by_cases hw : cost (u j) = W
    · rw [ite_eq_left hw, ite_eq_left hw, Nat.cast_mul, ← hs, pow_add]
      field_simp
    · simp [hw]
  intro k hk he
  unfold partTerm
  split
  next hw =>
    by_cases hc : co E y j (restP k) = 0
    · rw [hc, mul_zero, zero_mul]
    have hr' : total k = r := (mem_piAntidiag.mp hk).1
    have he' := rebuild k
    rw [hr', h.only j _ hw hc] at he'
    exact (he he'.symm).elim
  rfl

theorem Slice.rank_le (h : Slice E (base n M) M W u) :
    rank E ≤ ((M+n : ℕ) : ℕ∞) := by
  let a j := amplitude E (base n M) W j (u j)
  have hp : 0 < base n M := zero_lt_one.trans (base_gt _ _)
  have ha : ∃ j, a j ≠ 0 := by
    obtain ⟨j,hw,hc⟩ := h.hit
    refine ⟨j,?_⟩
    unfold a amplitude
    rw [ite_eq_left hw]
    exact div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne') hc)
      (by positivity)
  obtain ⟨r,hr,hr',hn⟩ := separated M a (fun j ↦ total (u j)) ha h.bound
  apply rank_le_of_ne E hr'
  intro hg
  have he := zero_parts E hg (base n M) W
  simp_rw [h.eval hp hr] at he
  exact hn he

end BipartiteRank.Front
