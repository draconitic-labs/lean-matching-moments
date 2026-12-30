module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# A triangular identity for powers on a geometric grid
-/

@[expose] public section
noncomputable section
open Finset
namespace BipartiteRank.Period

variable {R : Type*} [CommRing R]

def gauss (x : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _+1 => 0
  | i+1, h+1 => x^(h+1) * gauss x i (h+1) + gauss x i h

theorem gauss_next (x : R) (i h : ℕ) :
    gauss x (i+1) (h+1) = x^(h+1) * gauss x i (h+1) + gauss x i h := by rw [gauss]

def delta (x : R) (b : ℕ) := ∏ h ∈ range b, x^h * (x^(h+1)-1)

@[simp] theorem gauss_zero (x : R) (i : ℕ) : gauss x i 0 = 1 := by rw [gauss]

@[simp] theorem gauss_lt (x : R) {i b : ℕ} (h : i < b) : gauss x i b = 0 := by
  induction i generalizing b with
  | zero => cases b <;> [omega; rw [gauss]]
  | succ i ih =>
    cases b with
    | zero => omega
    | succ b => rw [gauss,ih (show i < b+1 by omega),ih (show i < b by omega)]; ring

@[simp] theorem gauss_self (x : R) (i : ℕ) : gauss x i i = 1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [gauss,gauss_lt x (Nat.lt_succ_self _),ih]; ring

@[simp] theorem gauss_one (i b : ℕ) : gauss (1:R) i b = (i.choose b : R) := by
  induction i generalizing b with
  | zero => cases b <;> simp [gauss]
  | succ i ih =>
    cases b with
    | zero => simp
    | succ b => rw [gauss,ih,ih,Nat.choose, Nat.cast_add,one_pow,one_mul,add_comm]

theorem map_gauss {S : Type*} [CommRing S] (f : R →+* S) (x : R) (i b : ℕ) :
    f (gauss x i b) = gauss (f x) i b := by
  induction i generalizing b with
  | zero => cases b <;> simp [gauss]
  | succ i ih => cases b <;> simp [gauss,ih]

theorem raise (x : R) (i h : ℕ) :
    (x^i-x^h) * gauss x i h = x^h * (x^(h+1)-1) * gauss x i (h+1) := by
  induction i generalizing h with
  | zero => cases h <;> simp [gauss]
  | succ i ih =>
    cases h with
    | zero =>
      have a := ih 0
      simp only [gauss_zero,pow_zero,one_mul] at a
      rw [gauss_zero,gauss_next x i 0]
      simp only [gauss_zero,pow_zero,pow_succ]
      linear_combination x * a
    | succ h =>
      rw [gauss_next x i h,gauss_next x i (h+1)]
      have a := ih h
      have b := ih (h+1)
      simp only [pow_succ] at a b ⊢
      linear_combination x * a + x^h * x^2 * b

theorem raise_term (x : R) (i h : ℕ) :
    x^i * (delta x h * gauss x i h) =
      x^h * (delta x h * gauss x i h) + delta x (h+1) * gauss x i (h+1) := by
  unfold delta
  rw [prod_range_succ]
  linear_combination (∏ a ∈ range h, x^a * (x^(a+1)-1)) * raise x i h

theorem split_sum (f g : ℕ → R) (b : ℕ) (h₀ : g 0 = 0) (hb : f (b+1) = 0) :
    (∑ h ∈ range (b+2), (f h + g h)) =
      (∑ h ∈ range (b+1), (f h + g (h+1))) := by
  rw [sum_add_distrib,sum_add_distrib,sum_range_succ,sum_range_succ' g,h₀,hb,add_zero,add_zero]

theorem geometric_expansion (x : R) (i b : ℕ) :
    (x^i)^b = ∑ h ∈ range (b+1), gauss x b h * (delta x h * gauss x i h) := by
  induction b with
  | zero => simp [delta]
  | succ b ih =>
    let t (h : ℕ) := delta x h * gauss x i h
    let f (h : ℕ) := gauss x b h * (x^h * t h)
    let g (h : ℕ) := if h = 0 then (0:R) else gauss x b (h-1) * t h
    have eq (h : ℕ) : gauss x (b+1) h * (delta x h * gauss x i h) = f h + g h := by
      cases h with
      | zero => simp [f,g,t]
      | succ h =>
        simp only [gauss_next x b h,f,g,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,t]
        ring
    rw [pow_succ',ih,mul_sum]
    simp only [eq]
    rw [split_sum f g b (by simp [g]) (by simp [f])]
    apply sum_congr rfl
    intro h _
    simp only [f,g,t,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    linear_combination gauss x b h * raise_term x i h

end BipartiteRank.Period
