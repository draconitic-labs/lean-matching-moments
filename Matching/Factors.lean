module

public import Matching.Border
import Mathlib.Tactic

/-!
# An exact-degree test of size at most twice the graph order

Use a rank factorization of the adjacency matrix in the two borders.
All entries in the test matrix are integral at integer coordinates.
-/

@[expose] public section
noncomputable section
open Finset PowerSeries Matrix

namespace BipartiteRank.Border

variable {n r : ℕ} {R : Type*} [CommRing R]
variable (E : Fin n → Fin n → Prop) [DecidableRel E]
variable (P : Matrix (Fin n) (Fin r) ℤ) (Q : Matrix (Fin r) (Fin n) ℤ)

def Factors : Prop := ∀ i j, ∑ a, P i a * Q a j = if E i j then 1 else 0

abbrev Idx (q r : ℕ) := Fin q × Fin r

def base (q : ℕ) (x y : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if E i j then (x^i.val * y^j.val)^q else 0

def left (q : ℕ) (x : R) : Matrix (Fin n) (Idx q r) R :=
  Matrix.of fun i u ↦ (P i u.2 : R) * (x^i.val)^u.1.val

def right (q : ℕ) (y : R) : Matrix (Idx q r) (Fin n) R :=
  Matrix.of fun u j ↦ (Q u.2 j : R) * (y^j.val)^u.1.val

def test (q : ℕ) (x y : R) :=
  fromBlocks (base E q x y) (left P q x) (-(right Q q y)) 0

theorem transfer {R' : Type*} [CommRing R'] (f : R →+* R') (q : ℕ) (x y : R) :
    f (test E P Q q x y).det = (test E P Q q (f x) (f y)).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [RingHom.mapMatrix_apply,test,base,left,right,apply_ite f]

variable (q : ℕ) (x y : ℚ)

def w (u : Idx q r) := q - u.1.val
def c (u : Idx q r) : ℚ := u.1.val.factorial / (q.factorial : ℚ)

def T : Matrix (Fin n) (Fin n) S :=
  Matrix.of fun i j ↦ C (q.factorial : ℚ) * shift (Projection.matrix E x y i j) q

def B : Matrix (Idx q r) (Fin n) S :=
  Matrix.of fun u j ↦ C ((c q u)⁻¹ * right Q q y u j) * X^u.1.val

theorem normal (u : Idx q r) : c q u ≠ 0 := by
  unfold c
  positivity

theorem cancel :
    diag (w (r := r) q) (c q) * B Q q y = (X : S)^q • (right Q q y).map C := by
  refine Matrix.ext fun u j ↦ ?_
  rw [diag,diagonal_mul,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,B,of_apply]
  have he : w q u + u.1.val = q := Nat.sub_add_cancel u.1.isLt.le
  calc
    _ = X ^ (w q u + u.1.val) * C (c q u * ((c q u)⁻¹ * right Q q y u j)) := by
      simp only [pow_add,map_mul]
      ring
    _ = _ := by rw [he,mul_inv_cancel_left₀ (normal q u)]

theorem layer (a : Factors E P Q) (i j : Fin n) (t : Fin q) :
    (∑ h, C (left P q x i (t,h)) * B Q q y (t,h) j) =
      C (q.factorial : ℚ) * (C (coeff t.val (Projection.matrix E x y i j)) * X^t.val) := by
  have ha : (∑ h, (P i h : ℚ) * (Q h j : ℚ)) = if E i j then 1 else 0 := by
    exact_mod_cast a i j
  let u := (q.factorial : ℚ) / (t.val.factorial : ℚ)
  have hh (h : Fin r) :
      C (left P q x i (t,h)) * B Q q y (t,h) j =
       C (((P i h : ℚ) * Q h j) * (u * (x^i.val*y^j.val)^t.val)) * X^t.val := by
    simp only [B,left,right,c,u,of_apply,inv_div,mul_pow,← mul_assoc,← map_mul]
    congr 2
    ring
  simp_rw [hh]
  rw [← sum_mul,← map_sum,← sum_mul,ha]
  by_cases e : E i j
  · simp only [Projection.matrix,of_apply,ite_eq_left e,one_mul,coeff_rescale,coeff_exp,
      Algebra.algebraMap_self,RingHom.id_apply,← mul_assoc,← map_mul]
    congr 2
    unfold u
    ring
  simp [Projection.matrix,e]

theorem assemble (a : Factors E P Q) :
    (X : S)^q • T E q x y + (left P q x).map C * B Q q y =
      C (q.factorial : ℚ) • Projection.matrix E x y := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,T,of_apply,
    Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Matrix.map_apply]
  simp_rw [layer E P Q q x y a i j]
  rw [← mul_sum,mul_left_comm,← mul_add,cut]

theorem head :
    (T E q x y).map constantCoeff = base E q x y := by
  ext i j
  rw [Matrix.map_apply,T,of_apply,map_mul,constantCoeff_C,← coeff_zero_eq_constantCoeff_apply,
    shift,coeff_mk,zero_add]
  by_cases e : E i j
  · simp only [Projection.matrix,base,of_apply,ite_eq_left e,coeff_rescale,coeff_exp,
      Algebra.algebraMap_self,RingHom.id_apply]
    have h : (q.factorial : ℚ) ≠ 0 := by positivity
    field_simp
  simp [Projection.matrix,base,e]

theorem total :
    (∑ u : Idx q r, w q u) = r * (q+1).choose 2 := by
  rw [Fintype.sum_prod_type]
  simp only [w,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ q-i),← sum_range_reflect (fun i ↦ q-i)]
  have he : (∑ t ∈ range q, (q-(q-1-t))) = ∑ t ∈ range q, (t+1) := by
    refine sum_congr rfl fun t ht ↦ ?_
    have := mem_range.mp ht
    omega
  have ha := sum_range_succ' (fun t : ℕ ↦ t) q
  simp only [add_zero] at ha
  rw [he,← ha,sum_range_id,Nat.choose_two_right]

theorem nonzero {L : ℕ} (a : Factors E P Q)
    (e : n*q = L + r * (q+1).choose 2)
    (h : (test E P Q q x y).det ≠ 0) : g E L ≠ 0 := by
  intro hz
  apply witness _ _ _ _ _ _ _ _ _ L (assemble E P Q q x y a) (cancel Q q y)
    (by intro j; unfold w; omega) _ _ (Projection.moment E x y L hz)
  · rw [Fintype.card_fin,total,Nat.mul_comm q n,e]
  · rw [head]
    have hc {ι κ : Type} (M : Matrix ι κ ℚ) : (M.map C).map constantCoeff = M := by
      ext; simp
    rw [hc,hc]
    exact h

theorem width (a : Factors E P Q) : (adjacency E).rank ≤ r := by
  have h : adjacency E = P.map (Int.castRingHom ℚ) * Q.map (Int.castRingHom ℚ) := by
    ext i j
    simp only [adjacency,of_apply,Matrix.mul_apply,Matrix.map_apply,Int.coe_castRingHom]
    exact_mod_cast (a i j).symm
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

theorem exact_rank (x y : ℤ) (a : Factors E P Q)
    (e : r * (q+1).choose 2 ≤ n*q)
    (h : (test E P Q q (x : R) (y : R)).det ≠ 0) :
    rank E = ((n*q - r * (q+1).choose 2 : ℕ) : ℕ∞) := by
  have hi : (test E P Q q x y).det ≠ 0 := by
    intro h0
    apply h
    have hf := transfer E P Q (Int.castRingHom R) q x y
    simpa only [h0,map_zero,Int.coe_castRingHom] using hf.symm
  have ha : (test E P Q q (x : ℚ) (y : ℚ)).det ≠ 0 := by
    have hf := transfer E P Q (Int.castRingHom ℚ) q x y
    simp only [Int.coe_castRingHom] at hf
    rw [← hf]
    exact Int.cast_ne_zero.mpr hi
  apply le_antisymm
  · exact rank_le_of_ne E le_rfl (nonzero E P Q q x y a (Nat.sub_add_cancel e).symm ha)
  · refine le_trans ?_ (Capacity.lower E q)
    exact ENat.natCast_le_natCast.mpr (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (width E P Q a)) _)

theorem within (r n q : ℕ) (hr : 0 < r) : n*q - r * (q+1).choose 2 ≤ n*(n-1)/2 := by
  have hr' : (q+1).choose 2 ≤ r * (q+1).choose 2 := Nat.le_mul_of_pos_left _ hr
  rw [Nat.choose_two_right] at hr' ⊢
  rw [Nat.add_sub_cancel] at hr' ⊢
  have h : 2*(n*q) ≤ n*(n-1) + (q+1)*q := by
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel]
      rcases le_or_gt q n with h|h
      · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le h
        rw [hu]
        nlinarith
      obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le h
      rw [hu]
      nlinarith
  have p : (q+1)*q = 2*((q+1)*q/2) := by
    have : Even ((q+1)*q) := by
      rcases Nat.even_or_odd q with e|e
      · exact e.mul_left _
      exact (e.add_one).mul_right _
    exact (Nat.mul_div_cancel' this.two_dvd).symm
  omega

theorem challenge (x y : ℤ) (a : Factors E P Q) (hr : 0 < r)
    (e : r * (q+1).choose 2 ≤ n*q)
    (h : (test E P Q q (x : R) (y : R)).det ≠ 0) :
    rank E ≤ ((n*(n-1)/2 : ℕ) : ℕ∞) := by
  rw [exact_rank E P Q q x y a e h]
  exact ENat.natCast_le_natCast.mpr (within r n q hr)

end BipartiteRank.Border
