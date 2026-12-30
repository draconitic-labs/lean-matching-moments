module

public import Matching.Rare
import Mathlib.Tactic

/-!
# Selecting a rare sum of two destinations
-/

@[expose] public section
noncomputable section
open Finset MvPolynomial

namespace BipartiteRank.Digits

variable {N p k : ℕ}

def front (b : ℕ) : Index :=
  Finsupp.single 0 1 + Finsupp.single 1 b

theorem front_eq (b : ℕ) (i j x y : Fin N) :
    cell i x + cell j y = front b ↔ i.val+j.val = 1 ∧ x.val+y.val = b := by
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp [cell,front] at h0 h1
    exact ⟨h0,h1⟩
  · rintro ⟨h0,h1⟩
    ext z
    fin_cases z <;> simp [cell,front,h0,h1]

theorem front_coeff (π : Perm N) (r s : Fin N) (hr : r.val = 0) (hs : s.val = 1) (b : ℕ) :
    ((f π)^2).coeff (front b) = if (π r).val + (π s).val = b then 2 else 0 := by
  have h (i j : Fin N) :
      (if cell i (π i) + cell j (π j) = front b then (1:ℤ) else 0) =
      (if i = r ∧ j = s ∧ (π r).val + (π s).val = b then 1 else 0) +
      (if i = s ∧ j = r ∧ (π r).val + (π s).val = b then 1 else 0) := by
    simp only [front_eq]
    have ne : r ≠ s := fun eq => by subst s; omega
    by_cases hij : i.val + j.val = 1
    · rcases show (i = r ∧ j = s) ∨ (i = s ∧ j = r) by
        simp only [← Fin.val_inj]; omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp [hij,ne]
      · simp [hij,ne.symm,add_comm]
    · have h1 : ¬(i = r ∧ j = s) := by simp only [← Fin.val_inj]; omega
      have h2 : ¬(i = s ∧ j = r) := by simp only [← Fin.val_inj]; omega
      simp [hij, ← and_assoc, h1,h2]
  have expansion : f π = ∑ i : Fin N, monomial (cell i (π i)) (1:ℤ) := by
    simp only [f, cell, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  rw [sq, expansion]
  simp only [sum_mul,mul_sum,coeff_sum,monomial_mul_monomial,one_mul,coeff_monomial,h,
    sum_add_distrib,ite_and]
  by_cases he : (π r).val + (π s).val = b <;> norm_num [he]

variable (E : Fin N → Fin N → Prop) [DecidableRel E]

theorem rank_rare_sum_prime (r s : Fin N) (hr : r.val = 0) (hs : s.val = 1)
    (b : ℕ) (hn : 5 ≤ N) (hk : 0 < k)
    (hp : p.Prime) (hb : k*(N-1) < p) (hd : 2*p+k ≤ N.choose 2)
    (hc : let A := (matchings E).filter fun π => (π r).val + (π s).val = b
          0 < A.card ∧ A.card ≤ 2*k+1) :
    rank E ≤ ((N.choose 2 : ℕ) : ℕ∞) := by
  have ht := digit_sizes hn hk hb
  have hnz : ((2:ℤ) : ZMod p) ≠ 0 := by
    have h : ((2:ℕ) : ZMod p) ≠ 0 := fun he =>
      (show 2 < p by omega).not_ge
        (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp he))
    simpa using h
  refine rank_mark (a := 2) E (front b) hp hnz hb (by omega) hd ?_ ?_
  · intro π _
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;>
      by_cases he : (π r).val + (π s).val = b <;>
        norm_num [mark, front_coeff π r s hr hs, h, he]
  · have eq : ((matchings E).filter fun π => mark 2 (front b) π ≠ 0) =
        ((matchings E).filter fun π => (π r).val + (π s).val = b) := by
      ext π
      simp [mark, front_coeff π r s hr hs]
    dsimp only
    rw [eq]
    exact ⟨hc.1,hc.2,hc.2.trans_lt ht⟩

theorem rank_rare_sum (r s : Fin N) (hr : r.val = 0) (hs : s.val = 1)
    (b : ℕ) (hk : 0 < k) (hn : 8*k < N)
    (hc : let A := (matchings E).filter fun π => (π r).val + (π s).val = b
          0 < A.card ∧ A.card ≤ 2*k+1) :
    rank E ≤ ((N.choose 2 : ℕ) : ℕ∞) := by
  obtain ⟨p,hp,hb,hd⟩ := digit_window (N := N) (a := 2) (by decide) hk hn
  exact rank_rare_sum_prime E r s hr hs b (by omega) hk hp hb hd hc

end BipartiteRank.Digits
