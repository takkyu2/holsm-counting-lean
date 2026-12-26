module

public import Holsm.KernelUniform
public import Holsm.PeierlsKernel

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace Ward

variable {ι : Type} [Fintype ι] {ρ : ι → Plane}
variable {s : Source} {J M r t δ : ℝ} {B : ι → s.G → Op s.E}
variable {p : AddChar s.G ℂ} {v q : Plane} {i j : s.G} {c b : Coeff s.G ι}

lemma current_herm (m : Observation s B J) (ρ : ι → Plane) (v : Plane) (i : s.G) :
    star (current s J B (dipole s.d ρ v) i) = current s J B (dipole s.d ρ v) i := by
  have he : star (potential s J B (dipole s.d ρ v) i) =
      -potential s J B (dipole s.d ρ v) i := by
    simp only [potential,spread,star_sum,star_smul,Complex.star_def,dipole,map_mul,
      Complex.conj_ofReal,Complex.conj_I,mul_neg,neg_smul,← Finset.sum_neg_distrib,
      fun a k => (m.single a).herm k]
  rw [current,bracket,star_sub,star_mul,star_mul,he,m.atoms.herm,neg_mul,mul_neg,neg_sub_neg]

def inBox (m : Observation s B J) (ρ : ι → Plane) :=
  kubo s.d s.h m.atoms.herm B s.inside J ρ (fun X => ⟪s.Ω,X s.Ω⟫_ℂ)

lemma inBox_eq (m : Observation s B J) (ha : (Fintype.card ι:ℝ) ≤ J)
    (hρ : ∀ a, ‖ρ a‖ ≤ J) (hv : ‖v‖ = 1) (R r : ℝ) :
    inBox m ρ R r v = contact s J B (dipole s.d ρ v) -
      (dynamics m ha (dipole_small m.atoms.grid hρ hv)).localValue kernel r R 0/r^2 := rfl

variable {S : ℕ → Source} {A : ∀ i, ι → (S i).G → Op (S i).E}

def electrical (m : ∀ i, Observation (S i) (A i) J) (ρ : ι → Plane) : UniformTests :=
  fun R r v i => inBox (m i) ρ R r v

lemma peierls (m : ∀ i, Observation (S i) (A i) J)
    (ha : (Fintype.card ι:ℝ) ≤ J) (hρ : ∀ a, ‖ρ a‖ ≤ J)
    {F : ℝ → Plane → ℝ} (h : uniformResponse (electrical m ρ) F) :
    uniformLimit (tests m ha ρ) F := by
  have hj := (m 0).atoms.grid.jpos
  filter_upwards [h,self_mem_nhdsWithin] with r hr hp
  change 0 < r at hp
  intro v hv ε he
  have hv' : ‖v‖ = 1 := by rcases hv with rfl|rfl <;> simp
  have hc := kernel_uniform (pad_pos hj) hp (show 0 < ε/2*r^2 by positivity)
  filter_upwards [hc] with n hn
  filter_upwards [hr v hv (ε/2) (by positivity)] with R hR
  filter_upwards [hR] with i hi
  refine (abs_sub_le _ (electrical m ρ R r v i) _).trans ((add_le_add ?_ hi).trans_eq
    (show ε/2+ε/2 = ε by ring))
  let d := dynamics (m i) ha (dipole_small (m i).atoms.grid hρ hv')
  rw [electrical,inBox_eq (m i) ha hρ hv',tests,uniformValue,sub_sub_sub_cancel_left,
    ← sub_div,abs_div,abs_of_pos (pow_pos hp 2),div_le_iff₀ (pow_pos hp 2),abs_sub_comm]
  exact hn d (current_herm (m i) ρ v) R

theorem optical_density (m : ∀ i, Observation (S i) (A i) J)
    (ha : (Fintype.card ι:ℝ) ≤ J) (hρ : ∀ a, ‖ρ a‖ ≤ J)
    (l : Tendsto (fun i => side (S i).G) atTop atTop)
    (g : Tendsto (fun i => breadth (S i).d) atTop atTop)
    (h : regularMask S) (hc : nearGround S) (hu : opticalBM (electrical m ρ)) :
    BM34 S (measured m ρ) := by
  obtain ⟨F,hf,hb⟩ := hu
  exact ⟨F,longitudinal m ha hρ l g h hc (peierls m ha hρ hf),hb⟩

end Ward

end Holsm
