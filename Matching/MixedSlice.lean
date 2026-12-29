module

public import Matching.MixedOrder

/-!
# Mixed degrees within a single cofactor

Fix any X-weight W following the expansion along row zero. Collect
terms by the deleted column j and the *total* degree d on the other
rows, preserving cancellation within each pair.
-/

@[expose] public section
noncomputable section
namespace BipartiteRank.Mixed

open Finset Polynomial
open Front Layers

variable {n : ℕ} (E : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel E]

abbrev YP := Polynomial ℚ

def cofactor (j : Fin (n+1)) (m : Fin n → ℕ) : YP :=
  if E 0 j then (-1)^j.val *
    (Matrix.of fun i l : Fin n =>
      if E i.succ (j.succAbove l) then (X : YP)^((j.succAbove l).val * m i)
      else 0).det
  else 0

theorem expand_zero (k : Fin (n+1) → ℕ) :
    (matrix E (X : YP) k).det =
      ∑ j, cofactor E j (restP k) * X^(j.val * k 0) := by
  rw [Matrix.det_succ_row_zero]
  refine sum_congr rfl fun j _ => ?_
  have b : (matrix E (X : YP) k).submatrix Fin.succ j.succAbove =
      Matrix.of fun i l : Fin n =>
        if E i.succ (j.succAbove l) then (X : YP)^((j.succAbove l).val * restP k i)
        else 0 := by
    ext i l
    simp [matrix,restP]
  rw [b]
  by_cases a : E 0 j <;> simp [cofactor,matrix,a]; ring

def amp (W : ℕ) (j : Fin (n+1)) (m : Fin n → ℕ) :=
  if cost m = W then (Nat.multinomial univ m : YP) * cofactor E j m else 0

abbrev Pair (n : ℕ) := Fin (n+1) × ℕ

def block (W : ℕ) (p : Pair n) : YP :=
  ∑ m ∈ piAntidiag (univ : Finset (Fin n)) p.2, amp E W p.1 m

def contrib (W : ℕ) (j : Fin (n+1)) (k : Fin (n+1) → ℕ) : YP :=
  if cost (restP k) = W then
    (Nat.multinomial univ k : YP) * (cofactor E j (restP k) * X^(j.val * k 0))
  else 0

theorem slice_eq_zero {r : ℕ} (z : g E r = 0) (W : ℕ) :
    ∑ j, ∑ k ∈ piAntidiag (univ : Finset (Fin (n+1))) r, contrib E W j k = 0 := by
  let u : Fin 2 → Polynomial YP := fun i => if i = 0 then X else C X
  have h0 := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom _) u) z
  have v : signed E (X : Polynomial YP) (C X) r = 0 := by
    rw [g_signed] at h0
    simpa only [signed,map_sum,map_mul,map_intCast,map_pow,MvPolynomial.eval₂Hom_X',
      show u 0 = X by rfl,show u 1 = C X by rfl,map_zero] using h0
  have w := congrArg (fun p : Polynomial YP => p.coeff W) v
  simp only [expansion,finsetSum_coeff,coeff_zero] at w
  rw [sum_comm]
  apply Eq.trans _ w
  refine sum_congr rfl fun k _ => ?_
  rw [mapped_det,← map_natCast (Polynomial.C : YP →+* Polynomial YP),
      ← map_mul,coeff_C_mul_X_pow,cost_rest,expand_zero]
  by_cases h : cost (restP k) = W
  · simp only [contrib,ite_eq_left h,ite_eq_left h.symm,mul_sum]
  · simp [contrib,h,Ne.symm h]

def sliceSet (W D : ℕ) :=
  ((univ : Finset (Fin (n+1))) ×ˢ range (D+1)).filter fun p => block E W p ≠ 0

def col (p : Pair n) := p.1.val

theorem one_degree (W r : ℕ) (j : Fin (n+1)) (d : ℕ) :
    atom Prod.snd col (block E W) r (j,d) =
      ∑ k ∈ (piAntidiag (univ : Finset (Fin (n+1))) r).filter
        (fun k => total (restP k) = d), contrib E W j k := by
  by_cases a : d ≤ r
  · simp only [atom,block,col,sum_mul]
    refine sum_bij' (fun m _ => join (r-d) m) (fun k _ => restP k) ?_ ?_ ?_ ?_ ?_
    · intro m h
      have t : total m = d := (mem_piAntidiag.mp h).1
      exact mem_filter.mpr ⟨mem_piAntidiag.mpr
        ⟨by change total _ = _; rw [total_join,t,Nat.sub_add_cancel a],fun _ _ => mem_univ _⟩,
        by rw [rest_join,t]⟩
    · intro k h
      exact mem_piAntidiag.mpr ⟨(mem_filter.mp h).2,fun _ _ => mem_univ _⟩
    · intro m _
      rw [rest_join]
    · intro k h
      obtain ⟨b,c⟩ := mem_filter.mp h
      have t : total k = r := (mem_piAntidiag.mp b).1
      rw [←c,←t,rebuild]
    intro m h
    have t : total m = d := (mem_piAntidiag.mp h).1
    rw [contrib,amp,rest_join,join_zero,multi_join,t,Nat.sub_add_cancel a,map_natCast,
        Nat.cast_mul]
    split <;> ring
  have q : ∀ k ∈ piAntidiag (univ : Finset (Fin (n+1))) r, total (restP k) ≠ d := by
    intro k hk
    have t : total k = r := (mem_piAntidiag.mp hk).1
    rw [total_rest] at t
    omega
  simp [atom,Nat.choose_eq_zero_of_lt (not_le.mp a),filter_eq_empty_iff.mpr q]

theorem test_zero {r D : ℕ} (z : g E r = 0) (hr : r ≤ D) (W : ℕ) :
    test Prod.snd col (block E W) (sliceSet E W D) r = 0 := by
  unfold test sliceSet
  rw [sum_filter]
  have eq (p : Pair n) : (if block E W p ≠ 0 then atom Prod.snd col (block E W) r p else 0) =
      atom Prod.snd col (block E W) r p := by
    by_cases b : block E W p = 0 <;> simp [b,atom]
  simp_rw [eq]
  rw [sum_product]
  apply Eq.trans _ (slice_eq_zero E z W)
  refine sum_congr rfl fun j _ => ?_
  have f : Set.MapsTo (fun k : Fin (n+1) → ℕ => total (restP k))
      ↑(piAntidiag (univ : Finset (Fin (n+1))) r) ↑(range (D+1)) := by
    intro k h
    have t : total k = r := (mem_piAntidiag.mp h).1
    rw [total_rest] at t
    change total (restP k) ∈ range (D+1)
    exact mem_range.mpr (by omega)
  rw [←sum_fiberwise_of_maps_to f]
  exact sum_congr rfl fun d _ => one_degree E W r j d

/-- A certificate at any weight. Each pair with nonzero combined
coefficient costs one test. There is no uniqueness requirement within a
cofactor or a given pair. -/
theorem rank_of_mixed {W D h : ℕ}
    (hit : ∃ p ∈ sliceSet E W D, p.2 ≤ h)
    (room : h + (sliceSet E W D).card ≤ D+1) : rank E ≤ (D : ℕ∞) := by
  have nz : ∀ p ∈ sliceSet E W D, block E W p ≠ 0 := fun _ b => (mem_filter.mp b).2
  have sep : Set.InjOn (fun p : Pair n => (col p,p.2)) (sliceSet E W D) := by
    intro p _ q _ u
    exact Prod.ext (Fin.ext (congrArg Prod.fst u)) (congrArg (fun a : ℕ × ℕ => a.2) u)
  obtain ⟨r,m,t⟩ := detect Prod.snd col (block E W) _ h D hit nz sep room
  exact rank_le_of_ne E (mem_Icc.mp m).2 fun z => t (test_zero E z (mem_Icc.mp m).2 W)

/-- The sharper bound with K equal to the number of surviving pairs.
The count can be taken at any cutoff D with enough room. -/
theorem by_count {W D h : ℕ}
    (hit : ∃ p ∈ sliceSet E W D, p.2 ≤ h)
    (room : h + (sliceSet E W D).card ≤ D+1) :
    rank E ≤ ((h + (sliceSet E W D).card - 1 : ℕ) : ℕ∞) := by
  let b := h + (sliceSet E W D).card - 1
  obtain ⟨p,hp,t⟩ := hit
  have pos := card_pos.mpr (show (sliceSet E W D).Nonempty from ⟨p,hp⟩)
  have sub (d e : ℕ) (l : d ≤ e) : sliceSet E W d ⊆ sliceSet E W e := by
    intro i m
    obtain ⟨z,v⟩ := mem_filter.mp m
    obtain ⟨x,y⟩ := mem_product.mp z
    exact mem_filter.mpr ⟨mem_product.mpr ⟨x,mem_range.mpr
      ((mem_range.mp y).trans_le (Nat.succ_le_succ l))⟩,v⟩
  have le : b ≤ D := by unfold b; omega
  have bd := card_le_card (sub b D le)
  apply rank_of_mixed E (W:=W) (h:=h) (D:=b)
  · exact ⟨p,mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_range.mpr
      (by unfold b; omega)⟩,(mem_filter.mp hp).2⟩,t⟩
  unfold b at *
  omega

end BipartiteRank.Mixed
