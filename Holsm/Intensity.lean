module

public import Holsm.BulkModes

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

open RayBound

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H : Op E} {g : ℝ → ℂ}

/-- The first (strictly finite time) filter evaluated on ground vectors. -/
def jetMap (h : IsSelfAdjoint H) (r : ℝ) := diag h (fun z => jet (z/r))
def readMap (h : IsSelfAdjoint H) (r : ℝ) (g : ℝ → ℂ) := diag h (fun z => g (z/r))

namespace BulkNet

variable {N : BulkNet} {U : Ultrafilter ℕ} {p q : N.Modes} {x y : Plane}
  {F : ℝ → ℝ} {T C r : ℝ} {v : N.Vector}
variable {J K γ c ρ : ℝ}

def probes (N : BulkNet) (r : ℝ) (i : ℕ) : (N.src i).G → Op (N.src i).E :=
  bundle (N.src i).d r (N.src i).probe

def jetLoad (N : BulkNet) (r : ℝ) (i : ℕ) :=
  ∑ x, ‖jetMap (N.valid i).pos.1 r (N.probes r i x (N.omega i))‖^2

def readLoad (N : BulkNet) (r : ℝ) (g : ℝ → ℂ) (i : ℕ) :=
  ∑ x, ‖readMap (N.valid i).pos.1 r g (jetMap (N.valid i).pos.1 r (N.probes r i x (N.omega i)))‖^2

def jetMax (N : BulkNet) (J : ℝ) := (4*opticalCost J) * variance N.J

def jetMin (N : BulkNet) (ρ c : ℝ) := ρ^2 / N.J * (((2048*N.J)⁻¹^2/2)^2*c)

lemma Scales.jet_pos (h : N.Scales J K γ c ρ) : 0 < N.jetMin ρ c ∧ 0 < N.jetMax J := by
  have hj := N.jpos
  have ha := h.cal.radius
  have hc := h.cal.cpos
  have hw := (zoom_spec h.cal.one).2.2.2.1
  have hw' : 0 < width J := by linarith
  unfold jetMin jetMax opticalCost variance diffConst
  constructor <;> positivity

lemma Scales.upper_load (h : N.Scales J K γ c ρ) (hb : N.Bottom)
    (hr : r ∈ Ioc (0:ℝ) 1) : ∀ᶠ i in atTop, N.jetLoad r i ≤ vol (N.src i).G * N.jetMax J := by
  filter_upwards [h.full hb hr] with i hi
  have hg := (N.valid i).micro.grid
  have hp := hr.1
  choose u hu using hg.zone
  let W (p : AddChar (N.src i).G ℂ) :=
    ‖jetMap (N.valid i).pos.1 r (four p (N.src i).probe (N.omega i))‖^2
  let C := 4*opticalCost J
  have hc : 0 < C := by
    have hw := (zoom_spec h.cal.one).2.2.2.1
    unfold C opticalCost
    linarith
  have ht (p : AddChar (N.src i).G ℂ) : r^2 * W p ≤ C * (r^4 + ‖u p‖^4) := by
    have hl := sample_jet_upper (N.valid i).pos hp (four p (N.src i).probe) (N.omega i)
    have hv := hi p _ (hu p).1 (by simpa using (hu p).2)
    unfold readings at hv
    unfold W C jetMap
    linear_combination r*hl + 4*hv
  unfold jetLoad probes bundle
  rw [collect_parse]
  apply le_of_mul_le_mul_left _ (show 0 < r^2 by positivity)
  rw [Finset.mul_sum]
  let f := envelope (N.src i).d r
  calc
    _ ≤ C * ∑ p, (r^4+‖u p‖^4)*‖raw f p‖^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p _
      change r^2 * (‖raw f p‖^2 * W p) ≤ _
      exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right (ht p) (sq_nonneg
        ‖raw f p‖)).trans_eq (by ring))
    _ ≤ C * (vol (N.src i).G * (variance N.J * r^2)) :=
      mul_le_mul_of_nonneg_left (raw_variance hg hr u hu) hc.le
    _ = _ := by unfold jetMax C; ring

lemma Scales.lower_load (h : N.Scales J K γ c ρ) (hb : N.Bottom)
    (hr : 0 < r) (hs : r ≤ 1/32) (hu : ratio J*r ≤ 1) (w : Band (loss J)) :
    ∀ᶠ i in atTop, vol (N.src i).G * N.jetMin ρ c ≤ N.readLoad r w.g i := by
  have hρ := h.cal.radius
  have hj := N.jpos
  have hc := h.cal.cpos
  have hρ' := h.cal.small.trans h.cal.gunit
  filter_upwards [h.lower_modes hb hr hu,N.grid_rate.eventually
    (ge_mem_nhds (mul_pos hρ hr))] with i hi ht
  have hg := (N.valid i).micro.grid
  have hv := breadth_pos (N.src i).d
  have he : 1/r ≤ breadth (N.src i).d := by
    rw [div_le_iff₀' hr]
    exact N.jone.trans ((div_le_iff₀ hv).mp (ht.trans (mul_le_of_le_one_left hr.le hρ')))
  let D := readMap (N.valid i).pos.1 r w.g * jetMap (N.valid i).pos.1 r
  let S := mesh (N.src i).d (center γ r) (ρ*r)
  let f := envelope (N.src i).d r
  let A := (2048*N.J)⁻¹^2/2
  have hl (p) (hp : p ∈ S) :
      (A/r^2)^2*(c*r^2) ≤ ‖raw f p‖^2 * ‖D (four p (N.src i).probe (N.omega i))‖^2 := by
    obtain ⟨x,hx,hx'⟩ := mesh_iff.mp hp
    have hx'' : ‖x‖ ≤ 2*r := by
      have hn := (norm_sub_norm_le _ _).trans hx'
      rw [h.cal.center_norm hr] at hn
      linarith [mul_le_mul_of_nonneg_right hρ' hr.le,mul_le_mul_of_nonneg_right h.cal.gunit hr.le]
    have h1 := raw_low hg hr hs he hx hx''
    have h2 := (hi p hp).trans
      (sample_jet (N.valid i).pos hr w.pos w.flat (four p (N.src i).probe) (N.omega i))
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) h1 _) ?_ (by positivity)
      (sq_nonneg _)
    apply le_of_mul_le_mul_left _ (show 0 < 8*r by positivity)
    unfold D jetMap readMap
    rw [eval_mul]
    linear_combination h2
  have hcard : vol (N.src i).G * (ρ*r)^2/N.J ≤ (S.card:ℝ) :=
    hg.dual _ _ ht (by nlinarith)
  change _ ≤ ∑ x, ‖D (collect f (N.src i).probe x (N.omega i))‖^2
  rw [collect_parse]
  calc
    _ = vol (N.src i).G * (ρ*r)^2/N.J * ((A/r^2)^2*(c*r^2)) := by
      unfold jetMin A; field_simp
    _ ≤ (S.card:ℝ) * ((A/r^2)^2*(c*r^2)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ _p ∈ S, (A/r^2)^2*(c*r^2) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := (Finset.sum_le_sum hl).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => by positivity))

end BulkNet

end Holsm
