module

public import Holsm.Instruments

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

def Spaced {I : Type} (p : Period) (f : I ↪ Site) :=
  Function.Injective (p.q ∘ f)

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
variable {r : Representation σ F} {X X' Y Y' : Op F} {t : Site}

variable {f : I ↪ Site} (u : Operation (Spins σ I))
variable (r : Representation σ F) (d : Spaced p f)

namespace Operation

def atColor (f : I ↪ Site) (c : p.G) (z : Site) : Module.End ℂ (Op F) :=
  if p.q z = c then (u.atPoint r (move z f)).act else 1

lemma colors_commute (S : Finset Site) (c : p.G) (d : Spaced p f) :
    (↑S : Set Site).Pairwise (Function.onFun Commute (u.atColor r (p:=p) f c)) := by
  intro x _ y _ hxy
  change Commute (u.atColor r f c x) (u.atColor r f c y)
  unfold atColor
  split_ifs with hx hy
  · apply u.disjoint
    intro i j h
    apply hxy
    have he := congrArg p.q h
    simp only [move_apply,map_add,hx,hy] at he
    have hij : i = j := d (add_left_cancel he)
    subst j
    exact add_right_cancel h
  · exact Commute.one_right _
  · exact Commute.one_left _
  · exact Commute.one_left _

def batch (d : Spaced p f) (c : p.G) (S : Finset Site) : Module.End ℂ (Op F) :=
  S.noncommProd _ (u.colors_commute r S c d)

@[simp] lemma empty (c : p.G) : u.batch r d c ∅ = 1 := by simp [batch]

lemma add_first (c : p.G) (z : Site) (S : Finset Site) (h : z ∉ S) :
    u.batch r d c (insert z S) = u.atColor r f c z * u.batch r d c S :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ h

lemma add_last (c : p.G) (z : Site) (S : Finset Site) (h : z ∉ S) :
    u.batch r d c (insert z S) = u.batch r d c S * u.atColor r f c z := by
  have he := Finset.noncommProd_erase_mul (insert z S) (Finset.mem_insert_self z S)
    (u.atColor r f c) (u.colors_commute r _ c d)
  change u.batch r d c ((insert z S).erase z) * u.atColor r f c z = u.batch r d c (insert z S) at he
  rw [Finset.erase_insert h] at he
  exact he.symm

lemma batch_unit (c : p.G) (S : Finset Site) : u.batch r d c S 1 = 1 := by
  induction S using Finset.induction_on with
  | empty => rw [empty]; rfl
  | @insert z S hz ih =>
    rw [u.add_first r d c z S hz,mul_apply_eq_comp,ih,atColor]
    split
    · exact unit _
    · rfl

lemma batch_pos (c : p.G) (S : Finset Site) (h : positive X) :
    positive (u.batch r d c S X) := by
  induction S using Finset.induction_on with
  | empty => rw [empty]; exact h
  | @insert z S hz ih =>
    rw [u.add_first r d c z S hz,mul_apply_eq_comp,atColor]
    split
    · exact pos _ ih
    · exact ih

lemma batch_extra (c : p.G) (g : K ↪ Site) (B : Op (Spins σ K))
    (S T : Finset Site) (h : ∀ z ∈ T, z ∉ touch g f) :
    u.batch r d c (S ∪ T) (r.π g B) = u.batch r d c S (r.π g B) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert z T hz ih =>
    have he : z ∉ touch g f := h z (Finset.mem_insert_self ..)
    have hh := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.union_insert]
    by_cases ha : z ∈ S ∪ T
    · rwa [Finset.insert_eq_of_mem ha]
    rw [u.add_last r d c z _ ha,mul_apply_eq_comp,atColor]
    split
    · have H (Y) := r.comm g (move z f) (fun i j hij => he (touches.mpr ⟨i,j,hij⟩)) B Y
      rw [fixed _ (H u.a) (H u.b)]
      exact hh
    · exact hh

lemma batch_restrict (c : p.G) (g : K ↪ Site) (B : Op (Spins σ K))
    (S : Finset Site) (h : touch g f ⊆ S) :
    u.batch r d c S (r.π g B) = u.batch r d c (touch g f) (r.π g B) := by
  have he := u.batch_extra r d c g B (touch g f) (S \ touch g f)
    (fun _ hi => (Finset.mem_sdiff.mp hi).2)
  rwa [Finset.union_sdiff_of_subset h] at he

end Operation

namespace Operation

lemma batch_move (c : p.G) (S : Finset Site) (h : r.Along t X X') :
    r.Along t (u.batch r d c S X) (u.batch r d (p.q t+c) (S.image (t+·)) X') := by
  induction S using Finset.induction_on with
  | empty => simpa
  | @insert z S hz ih =>
    have he : t+z ∉ S.image (t+·) := by
      intro h'
      obtain ⟨w,hw,hw'⟩ := Finset.mem_image.mp h'
      exact hz ((add_left_cancel hw') ▸ hw)
    rw [Finset.image_insert,u.add_first r d _ z _ hz,u.add_first r d _ _ _ he,
      mul_apply_eq_comp,mul_apply_eq_comp]
    simp only [atColor,map_add,add_right_inj,move_add]
    split
    · exact u.equivariant _ ih
    · exact ih

lemma batch_bare (c : p.G) (S : Finset Site) (h : ∀ z ∈ S, p.q z ≠ c) :
    u.batch r d c S = 1 := by
  induction S using Finset.induction_on with
  | empty => exact u.empty r d c
  | @insert z S hz ih =>
    rw [u.add_first r d c z S hz,atColor,ite_eq_right (h z (Finset.mem_insert_self ..)),
      one_mul,ih (fun _ hi => h _ (Finset.mem_insert_of_mem hi))]

lemma batch_one (S : Finset Site) (h : Set.InjOn p.q ↑S) (z : Site) (hz : z ∈ S) :
    u.batch r d (p.q z) S = (u.atPoint r (move z f)).act := by
  have he := u.add_first r d (p.q z) z (S.erase z) (Finset.notMem_erase _ _)
  have ha : ∀ w ∈ S.erase z, p.q w ≠ p.q z := by
    intro w hw hq
    obtain ⟨hn,hw'⟩ := Finset.mem_erase.mp hw
    exact hn (h hw' hz hq)
  rw [Finset.insert_erase hz,u.batch_bare r d _ _ ha,mul_one,atColor,ite_eq_left rfl] at he
  exact he

end Operation

end Spin

end Holsm
