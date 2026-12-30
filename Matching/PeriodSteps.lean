module

public import Matching.PeriodChoose
import Mathlib.Tactic

/-!
# Forward differences of a strided Pascal matrix
-/

@[expose] public section
noncomputable section
open Finset
namespace BipartiteRank.Period

variable {R : Type*} [CommRing R]

def step (p : ℕ) : ℕ → ℕ → ℕ → R
  | 0, s, l => s.choose l
  | h+1, s, l => step p h (s+p) l - step p h s l

theorem step_zero (p h s : ℕ) : step (R:=R) p (h+1) s 0 = 0 := by
  induction h generalizing s with
  | zero => simp [step]
  | succ h ih => rw [step,ih,ih,sub_zero]

theorem next_step (p h s l : ℕ) :
    step (R:=R) p h (s+1) (l+1) = step p h s (l+1) + step p h s l := by
  induction h generalizing s with
  | zero => simp [step,Nat.choose,add_comm]
  | succ h ih =>
    rw [step,step,step,show s+1+p=s+p+1 by omega,ih,ih]
    ring

theorem step_lt (p h s l : ℕ) (hl : l < h) : step (R:=R) p h s l = 0 := by
  induction l generalizing h s with
  | zero => cases h with
    | zero => omega
    | succ h => exact step_zero _ _ _
  | succ l ih =>
    cases h with
    | zero => omega
    | succ h =>
      have e (t : ℕ) : step (R:=R) p h (s+t) (l+1) = step p h s (l+1) := by
        induction t with
        | zero => simp
        | succ t ht => rw [← Nat.add_assoc,next_step,ih _ _ (by omega),add_zero,ht]
      rw [step,e,sub_self]

theorem step_self (p h s : ℕ) : step (R:=R) p h s h = (p:R)^h := by
  induction h generalizing s with
  | zero => simp [step]
  | succ h ih =>
    have e (t : ℕ) : step (R:=R) p h (s+t) (h+1) =
        step p h s (h+1) + (t:R) * (p:R)^h := by
      induction t with
      | zero => simp
      | succ t ht => rw [←Nat.add_assoc,next_step,ih,ht,Nat.cast_add,Nat.cast_one];ring
    rw [step,e,pow_succ];ring

theorem strided_expansion (p b s l : ℕ) :
    ((s+p*b).choose l : R) = ∑ h ∈ range (b+1), (b.choose h : R) * step p h s l := by
  induction b generalizing s with
  | zero => simp [step]
  | succ b ih =>
    let f (h : ℕ) := (b.choose h : R) * step p h s l
    let g (h : ℕ) := if h = 0 then (0:R) else (b.choose (h-1) : R) * step p h s l
    have eq (h : ℕ) : ((b+1).choose h : R) * step p h s l = f h + g h := by
      cases h with
      | zero => simp [f,g]
      | succ h =>
        simp only [Nat.choose_succ_succ' b h,f,g,Nat.succ_ne_zero,ite_false,
          Nat.add_sub_cancel,Nat.cast_add]
        ring
    rw [show s+p*(b+1)=(s+p)+p*b by ring,ih]
    simp only [eq]
    rw [split_sum f g b (by simp [g]) (by simp [f])]
    apply sum_congr rfl
    intro h _
    simp only [f,g,step,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    ring

end BipartiteRank.Period
