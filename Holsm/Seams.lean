module

public import Holsm.Ramp
public import Holsm.Restrict
public import Holsm.Split

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {τ h n : G → Op E} {J L : ℝ} {N : ℤ} {nb : G → Finset G}
  {p : AddChar G ℂ} {s : G → ℝ} {z : G}
variable {u : ℝ}

abbrev leftH (h : G → Op E) (L : ℝ) (s : G → ℝ) (u : ℝ) :=
  onSet h (fun i => front L u (s i))
abbrev rightH (h : G → Op E) (L : ℝ) (s : G → ℝ) :=
  onSet h (fun i => back L (s i))
abbrev leftQ (n : G → Op E) (L : ℝ) (s : G → ℝ) (u : ℝ) :=
  onSet n (fun i => first L u (s i))
abbrev rightQ (n : G → Op E) (L : ℝ) (s : G → ℝ) :=
  onSet n (fun i => last L (s i))
abbrev bufferQ (n : G → Op E) (L : ℝ) (s : G → ℝ) (u : ℝ) :=
  onSet n (fun i => bridge L u (s i))

def sideU (h n : G → Op E) (L : ℝ) (s : G → ℝ) (T : ℝ) (k : ℕ) (u : ℝ) :=
  rotated T k (leftH h L s u) (leftQ n L s u)
def sideZ (h n : G → Op E) (L : ℝ) (s : G → ℝ) (T : ℝ) (k : ℕ) :=
  rotated T k (rightH h L s) (rightQ n L s)

omit [AddCommGroup G] [FiniteDimensional ℂ E] in
lemma strip_split (n : G → Op E) (s : G → ℝ) (hL : 0 < L) (hu : u ∈ Icc 0 (L/32)) :
    SCharge n L s u = leftQ n L s u + rightQ n L s + bufferQ n L s u := by
  classical
  unfold SCharge leftQ rightQ bufferQ onSet
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold strip first last bridge
  by_cases h₁ : s i < u
  · simp [h₁.not_ge,show ¬L/4 ≤ s i by linarith [hu.2],
      show ¬3*L/16+u ≤ s i by linarith]
  by_cases h₂ : s i < 3*L/16+u
  · simp [le_of_not_gt h₁,h₂,h₂.not_ge,show ¬L/4 ≤ s i by linarith [hu.2],
      show s i < L/2 by linarith [hu.2]]
  by_cases h₃ : s i < L/4
  · simp [le_of_not_gt h₁,le_of_not_gt h₂,h₃,h₃.not_ge,h₂,show s i < L/2 by linarith]
  simp [le_of_not_gt h₁,le_of_not_gt h₃,h₂,h₃]

omit [FiniteDimensional ℂ E] in
lemma strip_shift (w : Winding nb L J p s) (n : G → Op E) (hu : u ∈ Icc 0 (L/32))
    (hL : 0 < L) : seamQ n s u + SCharge n L s u = SCharge n L s 0 := by
  classical
  unfold SCharge seamQ onSet
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold strip edge
  by_cases h : s i < u
  · simp [h,h.not_ge,(w.box i).1,show s i < L/2 by linarith [hu.2]]
  simp [h,le_of_not_gt h,(w.box i).1]

namespace LocalTerms

variable (a : LocalTerms τ h n N nb J) (w : Winding nb L J p s)
    (hl : 64*J ≤ L) (hu : u ∈ Icc 0 (L/32))
include a w hl hu

lemma farHH : Commute (leftH h L s u) (rightH h L s) := by
  have hL : 0 < L := by linarith [a.pos]
  apply onSet_pair
  intro i j hi hj
  exact a.localH i j fun he => front_remote hL hl (w.box i) hu hi
    ⟨by linarith [hj.1],hj.2.le⟩ (w.range _ _ he)

lemma farHQ {A : G → Prop} (ha : ∀ i, A i → 3*L/16 ≤ s i ∧ s i ≤ 5*L/8) :
    Commute (leftH h L s u) (onSet n A) := by
  have hL : 0 < L := by linarith [a.pos]
  apply onSet_pair
  intro i j hi hj
  exact a.localQ i j fun he => front_remote hL hl (w.box i) hu hi (ha _ hj) (w.range _ _ he)

omit hu in
lemma farQH {A : G → Prop} (ha : ∀ i, A i → s i ≤ 9*L/32) :
    Commute (onSet n A) (rightH h L s) := by
  have hL : 0 < L := by linarith [a.pos]
  apply Commute.symm
  apply onSet_pair
  intro i j hi hj
  exact a.localQ i j fun he => back_remote hL hl hi
    ⟨(w.box j).1,ha _ hj⟩ (w.range _ _ he)

lemma farY : Commute (leftH h L s u) (rightQ n L s) :=
  a.farHQ w hl hu (fun _ hi => ⟨by linarith [hi.1,hu.1,hu.2],by linarith [hi.2,hu.1,hu.2]⟩)

lemma farX : Commute (leftQ n L s u) (rightH h L s) :=
  a.farQH w hl (fun _ hi => by linarith [hi.2,hu.1,hu.2])

lemma usplit (T : ℝ) (ht : 0 < T) (k : ℕ) (t : ℝ) :
    rotated T k (onSet h (keep L u s)) (SCharge n L s u) t =
    sideU h n L s T k u t * sideZ h n L s T k t := by
  have hL : 0 < L := by linarith [a.pos]
  have he : onSet h (keep L u s) = leftH h L s u + rightH h L s :=
    onSet_union (fun _ hf hb => seam_disjoint hL hu hf hb) _
  rw [he,strip_split n s hL hu]
  exact split_rotation (onSet_star a.herm _) (onSet_star a.herm _)
    (onSet_star a.hermQ _) (a.farHH w hl hu) (a.farY w hl hu)
    (a.farX w hl hu) (a.q_pair ..)
    (a.farHQ w hl hu (A:=fun i => bridge L u (s i)) (fun _ hi =>
      ⟨by linarith [hi.1,hu.1],by linarith [hi.2]⟩))
    (a.farQH w hl (A:=fun i => bridge L u (s i))
      (fun _ hi => by linarith [hi.2])).symm
    (a.q_pair ..) (a.q_pair ..) ht k t

lemma sides_comm (T : ℝ) (k : ℕ) (t : ℝ) :
    Commute (sideU h n L s T k u t) (sideZ h n L s T k t) :=
  separated_comm (a.farHH w hl hu) (a.farY w hl hu) (a.farX w hl hu) (a.q_pair ..) T k t

lemma edge_comm (T : ℝ) (k : ℕ) (t : ℝ) :
    Commute (rot (seamQ n s u) t) (sideZ h n L s T k t) :=
  rot_comm (rotated_comm (a.farQH w hl (A:=fun i => edge u (s i))
    (fun i hi => by unfold edge at hi; linarith [hu.1,hu.2])) (a.q_pair ..) T k t) t

omit hu in
lemma sides_cov (hz : s z ≤ L/32) (T : ℝ) (k : ℕ) (t : ℝ) :
    τ z * sideU h n L s T k 0 t = sideU h n L s T k (s z) t * τ z := by
  have hL : 0 < L := by linarith [a.pos]
  have h₀ : s z ∈ Icc 0 (L/32) := ⟨(w.box z).1,hz⟩
  exact rotated_cov (onSet_cov z (a.covH z) (fun i =>
    front_translate hL h₀ (w.box i) (w.box _) (w.wrap z i)))
    (onSet_cov z (a.covQ z) (fun i => first_translate hL h₀
      (w.box i) (w.box _) (w.wrap z i))) T k t

end LocalTerms

end Holsm
