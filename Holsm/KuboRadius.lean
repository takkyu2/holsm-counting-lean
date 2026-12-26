module

public import Holsm.Electrical

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace Ward

variable {ι : Type} [Fintype ι] {ρ : ι → Plane}
variable {s : Source} {J M r t δ : ℝ} {B : ι → s.G → Op s.E}
variable {p : AddChar s.G ℂ} {v q : Plane} {i j : s.G} {c b : Coeff s.G ι}

lemma smaller (_m : Observation s B M) (h : J ≤ M)
    (ho : ∀ a i j, J < sep s.d i j → Commute (s.h i) (B a j))
    (i : s.G) (d : Coeff s.G ι) :
    Commute (s.h i) (potential s J B d i - potential s M B d i) := by
  classical
  have hu : patch s.d i J ⊆ patch s.d i M := by
    intro k hk; exact patch_iff.mpr ((patch_iff.mp hk).trans h)
  unfold potential spread
  rw [← Finset.sum_sdiff hu,add_comm,← sub_sub,sub_self,zero_sub]
  apply Commute.neg_right
  apply Commute.sum_right
  intro k hk
  have hx : J < sep s.d i k := not_le.mp (mt patch_iff.mpr (Finset.mem_sdiff.mp hk).2)
  apply commute_sum_scaled
  intro a _
  unfold mask
  split
  · exact ho a i k hx
  · exact Commute.zero_right _

lemma range_operators (m : Observation s B M) (h : J ≤ M)
    (ho : ∀ a i j, J < sep s.d i j → Commute (s.h i) (B a j))
    (d : Coeff s.G ι) :
    (∀ i, stress s J B d i = stress s M B d i) ∧ current s J B d = current s M B d := by
  let Y (L) := potential s L B d
  have hu (i : s.G) (L : ℝ) : Commute (star (Y L i)) (Y M i) := by
    unfold Y
    simp only [potential,spread,star_sum,star_smul]
    apply Commute.sum_left
    intro k _
    apply Commute.sum_left
    intro a _
    apply Commute.smul_left
    rw [(m.single a).herm]
    exact potential_comm m _ _ _
  have hc (i : s.G) : diamag (s.h i) (Y J i) = diamag (s.h i) (Y M i) := by
    simpa only [norm_one,one_pow,Complex.ofReal_one,one_smul] using
      reduce_stress (z:=1) (m.atoms.herm i)
        (show Commute (s.h i) (Y J i - (1:ℂ) • Y M i) by rw [one_smul]; exact smaller m h ho i d)
          (hu i J) (hu i M)
  have he : (fun i => bracket (s.h i) (Y J i)) = (fun i => bracket (s.h i) (Y M i)) :=
    funext fun i => bracket_eq (smaller m h ho i d)
  exact ⟨hc,he⟩

lemma range_eq (m : Observation s B M) (h : J ≤ M)
    (ho : ∀ a i j, J < sep s.d i j → Commute (s.h i) (B a j))
    (ρ : ι → Plane) (R r : ℝ) (v : Plane) :
    kubo s.d s.h m.atoms.herm B s.inside J ρ (fun X => ⟪s.Ω,X s.Ω⟫_ℂ) R r v =
      inBox m ρ R r v := by
  obtain ⟨hc,he⟩ := range_operators m h ho (dipole s.d ρ v)
  change contact s J B (dipole s.d ρ v) -
    actual s.d (fun i j => if sep s.d i j ≤ R then
      ⟪s.Ω,localCorr (fragment_herm s.d m.atoms.herm j R) kernel r
        (current s J B (dipole s.d ρ v)) i j s.Ω⟫_ℂ else 0) 0 / r^2 = _
  simp only [contact,hc,he]
  rfl

end Ward

end Holsm
