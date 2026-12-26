module

public import Holsm.WardMean
public import Holsm.Kubo

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace Ward

variable {ι : Type} [Fintype ι] {ρ : ι → Plane}
variable {s : Source} {J M r t δ : ℝ} {B : ι → s.G → Op s.E}
variable {p : AddChar s.G ℂ} {v q : Plane} {i j : s.G} {c b : Coeff s.G ι}

def potential (s : Source) (J : ℝ) (B : ι → s.G → Op s.E) (c : Coeff s.G ι) :=
  spread s.d J (mask s B) c

def current (s : Source) (J : ℝ) (B : ι → s.G → Op s.E) (c : Coeff s.G ι) (i : s.G) :=
  bracket (s.h i) (potential s J B c i)

def stress (s : Source) (J : ℝ) (B : ι → s.G → Op s.E) (c : Coeff s.G ι) (i : s.G) :=
  diamag (s.h i) (potential s J B c i)

def contact (s : Source) (J : ℝ) (B : ι → s.G → Op s.E) (c : Coeff s.G ι) :=
  (∑ i, energy (stress s J B c i) s.Ω) / vol s.G

open Classical in
def fringe (s : Source) (J : ℝ) (ι : Type) : Coeff s.G ι :=
  fun i _ _ => if i ∈ s.core J then 0 else 1

def shift (s : Source) (ρ : ι → Plane) (q : Plane) (p : AddChar s.G ℂ) :
    Coeff s.G ι :=
  fun i k a => p (-(k-i)) * orbitPhase q (ρ a) - 1

def exactShift (s : Source) (J : ℝ) (ρ : ι → Plane) (q : Plane) (p : AddChar s.G ℂ) :=
  shift s ρ q p + fringe s J ι

def size (s : Source) (J : ℝ) (c : Coeff s.G ι) (R : ℝ) :=
  ∀ i k, sep s.d i k ≤ J → ∀ a, ‖c i k a‖ ≤ R

lemma potential_add (s : Source) (J : ℝ) (B : ι → s.G → Op s.E) (c b : Coeff s.G ι)
    (i : s.G) : potential s J B (c+b) i = potential s J B c i + potential s J B b i := by
  simp only [potential,spread,Pi.add_apply,add_smul,Finset.sum_add_distrib]

lemma potential_smul (s : Source) (J : ℝ) (B : ι → s.G → Op s.E) (c : Coeff s.G ι)
    (i : s.G) (z : ℂ) : potential s J B (z • c) i = z • potential s J B c i := by
  simp only [potential,spread,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

lemma current_add (s : Source) (J : ℝ) (B : ι → s.G → Op s.E) (c b : Coeff s.G ι)
    (i : s.G) : current s J B (c+b) i = current s J B c i + current s J B b i := by
  simp only [current,potential_add,bracket,mul_add,add_mul]
  abel

lemma current_smul (s : Source) (J : ℝ) (B : ι → s.G → Op s.E) (c : Coeff s.G ι)
    (i : s.G) (z : ℂ) : current s J B (z • c) i = z • current s J B c i := by
  simp only [current,potential_smul,bracket,mul_smul_comm,smul_mul_assoc,smul_sub]

lemma potential_fringe (s : Source) (J : ℝ) (B : ι → s.G → Op s.E) (i : s.G)
    (hi : i ∉ s.edge J) : potential s J B (fringe s J ι) i = 0 := by
  classical
  by_cases he : i ∈ s.core J
  · simp [potential,spread,fringe,he]
  apply Finset.sum_eq_zero
  intro k hk
  have hh : k ∉ s.inside := fun ha =>
    hi (Source.edge_iff.mpr ⟨⟨k,ha,patch_iff.mp hk⟩,he⟩)
  simp [mask,hh]

lemma current_fringe (s : Source) (J : ℝ) (B : ι → s.G → Op s.E) (i : s.G)
    (hi : i ∉ s.edge J) : current s J B (fringe s J ι) i = 0 := by
  simp only [current,potential_fringe _ _ _ _ hi,bracket,mul_zero,zero_mul,sub_self]

end Ward

end Holsm
