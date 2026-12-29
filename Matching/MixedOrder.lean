module

public import Matching.Envelope
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Order.Interval.Finset.Nat

/-!
# A mixed exponential sum over ℚ[Y]

For weights eᵢ and degrees dᵢ take the sequence of polynomials
    Bᵣ = ∑ᵢ (r choose dᵢ) Y^(eᵢ(r−dᵢ)) Qᵢ(Y).
If all Qᵢ are nonzero and the pairs (eᵢ,dᵢ) are distinct, then some
Bᵣ is nonzero among the first k tests starting at the minimum degree.
Here k counts pairs, even when a single weight has many degrees.
-/

@[expose] public section
noncomputable section
namespace BipartiteRank.Mixed
open Finset Polynomial

variable {α : Type} (d e : α → ℕ) (Q : α → Polynomial ℚ) (s : Finset α)

def through (i : α) : Line := (e i, ((Q i).natDegree:ℤ) - e i * (d i:ℤ))

theorem through_height {i : α} {r : ℕ} (act : d i ≤ r) :
    height (through d e Q i) r = ((Q i).natDegree + e i * (r-d i) : ℕ) := by
  simp only [height,through,Nat.cast_add,Nat.cast_mul,Nat.cast_sub act]
  ring

def atom (r : ℕ) (i : α) :=
  Q i * X ^ (e i * (r-d i)) * C ((r.choose (d i)):ℚ)

def test (r : ℕ) := ∑ i ∈ s, atom d e Q r i

/-- Extract the coefficient at the winning height. Only the winning
line contributes. Terms on this line enter at their own binomial index. -/
theorem peak_coeff {r : ℕ} {u : Line} (nz : ∀ i ∈ s, Q i ≠ 0)
    (_w : Wins d (through d e Q) s u r)
    (uniq : ∀ j ∈ s, d j ≤ r → through d e Q j ≠ u →
      height (through d e Q j) r < height u r) :
    (test d e Q s r).coeff (height u r).toNat =
    bin d (groupOf (through d e Q) s u) (fun i => (Q i).leadingCoeff) r := by
  rw [test,finsetSum_coeff,bin,groupOf,sum_filter]
  refine sum_congr rfl fun i hi => ?_
  rw [atom,coeff_mul_C]
  by_cases a : d i ≤ r
  · have b := through_height d e Q a
    split
    next h =>
      rw [←h,b,Int.toNat_natCast,coeff_mul_X_pow,coeff_natDegree]
    next h =>
      have q := uniq _ hi a h
      rw [b] at q
      have g : (Q i * X ^ (e i * (r-d i))).natDegree < (height u r).toNat := by
        rw [natDegree_mul_X_pow _ (nz _ hi)]
        omega
      rw [coeff_eq_zero_of_natDegree_lt g,zero_mul]
  simp [Nat.choose_eq_zero_of_lt (not_le.mp a)]

theorem detect (h D : ℕ) (hstart : ∃ i ∈ s, d i ≤ h)
    (nz : ∀ i ∈ s, Q i ≠ 0) (inj : Set.InjOn (fun i => (e i,d i)) s)
    (room : h + s.card ≤ D + 1) :
    ∃ r ∈ Icc h D, test d e Q s r ≠ 0 := by
  by_contra! z
  let T := Icc h (D+1)
  have live (r) (hr : r ∈ T) : ∃ i ∈ s, d i ≤ r := by
    obtain ⟨i,m,a⟩ := hstart
    exact ⟨i,m,a.trans (mem_Icc.mp hr).1⟩
  have one (u : Line) : Set.InjOn d (groupOf (through d e Q) s u) := by
    intro i hi j hj l
    obtain ⟨p,a⟩ := mem_filter.mp hi
    obtain ⟨q,b⟩ := mem_filter.mp hj
    exact inj p q (Prod.ext (congrArg (fun v : Line => v.1) (a.trans b.symm)) l)
  have more : T.card ≤ s.card := by
    apply count_samples d (through d e Q) s (fun i => (Q i).leadingCoeff) T D live
      (fun _ m => (mem_Icc.mp m).2)
      (fun i m => leadingCoeff_ne_zero.mpr (nz i m)) one
    intro r m hr u w g
    rw [←peak_coeff d e Q s nz w g,z _ (mem_Icc.mpr ⟨(mem_Icc.mp m).1,hr⟩),coeff_zero]
  dsimp [T] at more
  rw [Nat.card_Icc] at more
  omega

end BipartiteRank.Mixed
