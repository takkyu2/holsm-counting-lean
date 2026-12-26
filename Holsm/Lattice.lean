module

public import Holsm.Optics
public import Holsm.Packet

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {d : G → Plane} {J r : ℝ} {x y z : G} {p q : AddChar G ℂ} {u v : Plane}

lemma vol_one (G : Type) [Fintype G] [Nonempty G] : 1 ≤ vol G := by
  unfold vol; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero (α:=G))
lemma vol_pos (G : Type) [Fintype G] [Nonempty G] : 0 < vol G :=
  zero_lt_one.trans_le (vol_one G)
lemma side_sq (G : Type) [Fintype G] : side G ^2 = vol G :=
  Real.sq_sqrt (by unfold vol; positivity)
lemma side_pos (G : Type) [Fintype G] [Nonempty G] : 0 < side G :=
  Real.sqrt_pos.mpr (vol_pos G)
lemma side_one (G : Type) [Fintype G] [Nonempty G] : 1 ≤ side G := by
  nlinarith [side_sq G,vol_one G,side_pos G]

lemma breadth_pos (d : G → Plane) : 0 < breadth d :=
  div_pos (vol_pos _) (by positivity)

lemma Grid.jpos (h : Grid d J) : 0 < J := zero_lt_one.trans_le h.one
lemma Grid.sep_self (h : Grid d J) (x : G) : sep d x x = 0 := by simp [sep,h.zero]
lemma Grid.sep_symm (h : Grid d J) (x y : G) : sep d x y = sep d y x := by
  rw [sep,sep,← h.neg,neg_sub]
lemma Grid.tri (h : Grid d J) (x y z : G) : sep d x z ≤ sep d x y + sep d y z := by
  simpa only [sep,sub_add_sub_cancel] using h.add (x-y) (y-z)

omit [Fintype G] in
lemma sep_nn (d : G → Plane) (x y : G) : 0 ≤ sep d x y := norm_nonneg _

lemma patch_iff : y ∈ patch d x r ↔ sep d x y ≤ r := by
  classical
  simp [patch]

lemma mesh_iff : p ∈ mesh d u r ↔ ∃ v, matchesAt d p v ∧ ‖v-u‖ ≤ r := by
  classical
  simp [mesh]

omit [Fintype G] in
lemma matchesAt.add (hp : matchesAt d p u) (hq : matchesAt d q v) :
    matchesAt d (p+q) (u+v) := by
  intro x
  rw [AddChar.add_apply,hp,hq]
  simp only [phase,← Complex.exp_add,pairing,Prod.fst_add,Prod.snd_add]
  push_cast
  ring_nf

lemma matchesAt.sub (hp : matchesAt d p u) (hq : matchesAt d q v) :
    matchesAt d (p-q) (u-v) := by
  intro x
  rw [AddChar.sub_apply,AddChar.map_neg_eq_conj,hp,hq,← phase_neg]
  simp only [phase,← Complex.exp_add,pairing,Prod.fst_sub,Prod.snd_sub]
  push_cast
  ring_nf

lemma matchesAt.neg (hp : matchesAt d p u) :
    matchesAt d (-p) (-u) := by
  intro x
  rw [AddChar.neg_apply,AddChar.map_neg_eq_conj,hp,← phase_neg]
  simp [phase,pairing,add_comm]

lemma Grid.point (h : Grid d J) (q : Plane) (hs : J/breadth d ≤ 1) :
    ∃ p u, matchesAt d p u ∧ ‖u-q‖ ≤ J/breadth d := by
  have := h.dual q _ le_rfl hs
  have hj := h.jpos
  have hl := breadth_pos d
  have hv := vol_pos G
  have hp : 0 < ((mesh d q (J/breadth d)).card:ℝ) := lt_of_lt_of_le (by positivity) this
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (by exact_mod_cast hp : 0 < (mesh d q (J/breadth d)).card)
  exact ⟨p,mesh_iff.mp hp⟩

lemma pair_le (u v : Plane) : |pairing u v| ≤ 2*‖u‖*‖v‖ := by
  have h₁ (x : Plane) : |x.1| ≤ ‖x‖ := by simp [Prod.norm_def]
  have h₂ (x : Plane) : |x.2| ≤ ‖x‖ := by simp [Prod.norm_def]
  unfold pairing
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul (h₁ u) (h₁ v) (abs_nonneg _) (norm_nonneg _),
    mul_le_mul (h₂ u) (h₂ v) (abs_nonneg _) (norm_nonneg _)]

end Holsm
