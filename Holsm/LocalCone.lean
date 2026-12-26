module

public import Holsm.Micro

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Real

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

variable {d : G → Plane} {h n : G → Op E} {J R D t : ℝ} {A B : Op E} {x : G}

def degree (J : ℝ) := J*(1+J)^2
def rate (J R : ℝ) := speed J (degree J) (R*J)

lemma degree_pos (h : 0 < J) : 0 < degree J := by unfold degree; positivity
lemma rate_pos (h : 0 < J) (R : ℝ) : 0 < rate J R := by unfold rate speed degree; positivity

lemma bare_cone {X : G → Op E} (grid : Grid d J)
    (hX : ∀ i, star (X i) = -X i ∧ ‖X i‖ ≤ J)
    (hl : ∀ i j, J < sep d i j → Commute (X i) (X j))
    (ha : star A = -A) (hu : ‖A‖ ≤ J) (hb : ‖B‖ ≤ J)
    (hs : ∀ i, J < sep d x i → Commute A (X i))
    (he : 0 < D → Commute A B)
    (hf : ∀ i, sep d x i < D → Commute (X i) B)
    (hr : 0 < R) (ht : 0 ≤ t) :
    ‖bracket A (evolve (∑ i, X i) B t)‖ ≤ 2*J^2*exp (rate J R*t-R*D) := by
  classical
  let s : G ↪ Option G := ⟨some,Option.some_injective _⟩
  let Y (i : Option G) := i.elim A X
  let y (i : Option G) := i.getD x
  let P := Finset.univ.map s
  let N := fun i => (patch d (y i) J).map s
  let u := fun i => R*(D-sep d x (y i))
  have hj := grid.jpos
  have h1 (i : Option G) : star (Y i) = -Y i ∧ ‖Y i‖ ≤ J := by
    cases i with
    | none => exact ⟨ha,hu⟩
    | some i => exact hX i
  have hh : ShortRange Y B P N u J (degree J) (R*J) := by
    refine ⟨hb,fun i => ⟨(h1 i).1,(h1 i).2,?_,?_,?_,?_,?_⟩⟩
    · have hi : sep d x (y i) < D → Commute (Y i) B := by
        cases i with
        | some i => exact hf i
        | none => simpa [y,Y,grid.sep_self] using he
      intro h0
      exact (hi (sub_pos.mp (pos_of_mul_pos_right h0 hr.le))).eq
    · exact Finset.map_subset_map.mpr (Finset.subset_univ _)
    · unfold N; rw [Finset.card_map]
      exact grid.upper _ _ hj.le
    · intro j hj hne
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hj
      have hu : J < sep d (y i) j := lt_of_not_ge fun h =>
        hne (Finset.mem_map.mpr ⟨j,patch_iff.mpr h,rfl⟩)
      cases i with
      | none => exact (hs j hu).eq
      | some i => exact (hl i j hu).eq
    · intro j hj
      obtain ⟨j,hj',rfl⟩ := Finset.mem_map.mp hj
      have h2 := (grid.tri x (y i) j).trans (add_le_add le_rfl (patch_iff.mp hj'))
      change R*(D-sep d x (y i)) ≤ R*(D-sep d x j)+R*J
      linarith [mul_le_mul_of_nonneg_left h2 hr.le]
  have hz := hh.cone hj (degree_pos hj) ht none
  have hu' : u none = R*D := by simp [u,y,grid.sep_self]
  have hy : ∑ i ∈ P, Y i = ∑ i, X i := by unfold P; rw [Finset.sum_map]; rfl
  rw [hy,hu'] at hz
  exact hz.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))

omit [FiniteDimensional ℂ E] in
lemma norm_i (X : Op E) : ‖Complex.I • X‖ = ‖X‖ := by rw [norm_smul,Complex.norm_I,one_mul]

lemma symm_cone (m : Micro d h n J) (ha : star A = A) (hu : ‖A‖ ≤ J) (hb : ‖B‖ ≤ J)
    (hs : ∀ i, J < sep d x i → Commute A (h i))
    (he : 0 < D → Commute A B) (hf : ∀ i, sep d x i < D → Commute (h i) B)
    (hr : 0 < R) (t : ℝ) :
    ‖bracket A (evolve (Complex.I • bulk h) B t)‖ ≤
      2*J^2*exp (rate J R * |t| - R*D) := by
  have hi (X : G → Op E) (hX : ∀ i, star (X i) = -X i ∧ ‖X i‖ ≤ J)
      (hl : ∀ i j, J < sep d i j → Commute (X i) (X j))
      (hs' : ∀ i, J < sep d x i → Commute (Complex.I • A) (X i))
      (hf' : ∀ i, sep d x i < D → Commute (X i) B) :
      ‖bracket A (evolve (∑ i, X i) B |t|)‖ ≤ 2*J^2*exp (rate J R * |t| - R*D) := by
    have hh := bare_cone m.grid hX hl (iskew ha) ((norm_i _).le.trans hu) hb hs'
      (fun hd => (he hd).smul_left _) hf' hr (abs_nonneg t)
    simpa only [bracket,smul_mul_assoc,mul_smul_comm,← smul_sub,norm_i] using hh
  rcases le_total 0 t with ht|ht
  · simpa only [bulk,Finset.smul_sum,abs_of_nonneg ht] using
      hi (fun i => Complex.I • h i) (fun i => ⟨iskew (m.herm i),(norm_i _).le.trans (m.bound i)⟩)
        (fun i j hh => ((m.disjoint i j hh).smul_left _).smul_right _)
        (fun i hh => ((hs i hh).smul_left _).smul_right _) (fun i hh => (hf i hh).smul_left _)
  · have hk := hi (fun i => -(Complex.I • h i))
      (fun i => ⟨by rw [star_neg,iskew (m.herm i)],by rw [norm_neg,norm_i]; exact m.bound i⟩)
      (fun i j hh => (((m.disjoint i j hh).smul_left _).smul_right _).neg_left.neg_right)
      (fun i hh => ((hs i hh).smul_left _).smul_right _ |>.neg_right)
      (fun i hh => (hf i hh).smul_left _ |>.neg_left)
    simpa only [bulk,Finset.smul_sum,abs_of_nonpos ht,Finset.sum_neg_distrib,
      evolve,neg_smul,smul_neg,neg_neg] using hk

end Holsm
