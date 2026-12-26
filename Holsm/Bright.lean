module

public import Holsm.Interior

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- A uniformly bounded raising operator at center x. -/
def packetOp {H : Op E} {ε : ℝ} (h : IsSelfAdjoint H)
    (d : G → Plane) (n : G → Op E) (r α : ℝ) (w : Band ε) (x : G) :=
  selectedBand h r α w (bundle d r n x)

lemma packet_herm {d : G → Plane} {h n : G → Op E} {J : ℝ}
    (m : Micro d h n J) (r : ℝ) (x : G) : IsSelfAdjoint (bundle d r n x) :=
  collect_herm _ m.charge _

lemma choose_alpha {d : ℝ} (hd : 0 < d) (M D : ℝ) :
    ∃ α ∈ Ioc (0:ℝ) 1, 2*(α*D)^2*M ≤ d/4 := by
  have ht : Tendsto (fun x : ℝ => 2*(x*D)^2*M) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((((hh.mul_const D).pow 2).const_mul 2).mul_const M)
  have hv : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)]
      with x hx hx'
    exact ⟨hx,hx'⟩
  exact (hv.and (ht.eventually (ge_mem_nhds (by positivity : 0 < d/4)))).exists

lemma gain_arith {d M α r V l s z D : ℝ} (ha : 0 < α) (hr : 0 < r) (hv : 0 < V)
    (hh : 2*(α*D)^2*M ≤ d/4) (hl : V*d ≤ l + V*(d/2)) (hz : z ≤ V*M)
    (hs : α^2*r*l ≤ 2*s + 2*(α*D)^2*(α^2*r)*z) :
    V * ((α^2*d/8)*r) ≤ s := by
  linear_combination V*α^2*r/2*hh + α^2*r/2*hl + (α*D)^2*(α^2*r)*hz + hs/2

namespace BulkNet

variable {N : BulkNet} {U : Ultrafilter ℕ} {p q : N.Modes} {x y : Plane}
  {F : ℝ → ℝ} {T C r : ℝ} {v : N.Vector}
variable {J K γ c ρ : ℝ}

def packet (N : BulkNet) (r α : ℝ) {ε : ℝ} (w : Band ε) (i : ℕ) :=
  packetOp (N.valid i).pos.1 (N.src i).d (N.src i).n r α w

def power (N : BulkNet) (r α : ℝ) {ε : ℝ} (w : Band ε) (i : ℕ) (x : (N.src i).G) :=
  ‖N.packet r α w i x (N.omega i)‖^2

def Bright (N : BulkNet) {ε : ℝ} (w : Band ε) (α d r₀ : ℝ) : Prop :=
  ∀ r ∈ Ioc (0:ℝ) r₀, ∀ R ≥ 1/r, ∀ᶠ i in atTop,
    vol (N.src i).G * (d*r) ≤ ∑ x ∈ (N.src i).core R, N.power r α w i x

lemma Scales.bright (a : N.Scales J K γ c ρ) (hb : N.Bottom) (hi : N.Interior)
    (w : Band (loss J)) :
    ∃ α ∈ Ioc (0:ℝ) 1, ∃ d r₀ : ℝ, 0 < d ∧ r₀ ∈ Ioc (0:ℝ) 1 ∧ N.Bright w α d r₀ := by
  obtain ⟨D,hD,hd⟩ := jet_band _ (double_pos N.jpos).le w
  obtain ⟨hl,hu⟩ := a.jet_pos
  obtain ⟨α,ha,hd'⟩ := choose_alpha hl (N.jetMax J) D
  have hα := ha.1
  have hm := (ratio_spec a.cal.one).1
  have hm' : 0 < ratio J := by linarith
  let r₀ := min (1/32) (1/ratio J)
  have hr₀ : r₀ ∈ Ioc (0:ℝ) 1 := ⟨by unfold r₀; positivity,(min_le_left ..).trans (by norm_num)⟩
  refine ⟨α,ha,α^2*N.jetMin ρ c/8,r₀,by positivity,hr₀,?_⟩
  intro r hr R hR
  have hp := hr.1
  have hs : r ∈ Ioc (0:ℝ) 1 := ⟨hp,hr.2.trans hr₀.2⟩
  have hm'' := (le_div_iff₀' hm').mp (hr.2.trans (min_le_right ..))
  filter_upwards [a.upper_load hb hs,a.lower_load hb hp (hr.2.trans (min_le_left ..)) hm'' w,
    N.load_waste hb hi w hs hR (half_pos hl)] with i hx hy hz
  apply gain_arith hα hp (vol_pos _) hd' (hy.trans hz) hx
  let Z (x : (N.src i).G) := ‖jetMap (N.valid i).pos.1 r (N.probes r i x (N.omega i))‖^2
  have hh : ∑ x ∈ (N.src i).core R, Z x ≤ N.jetLoad r i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by positivity)))
  unfold insideLoad
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hxx => ?_
  have hv := N.valid i
  have he := Source.core_identity hv hp hR hxx
  have hq : IsSelfAdjoint (N.probes r i x) := collect_herm _ ((N.src i).probe_star hv) _
  have ht := hd hv.pos hq hp (Source.probe_double hv hs x he)
  unfold power packet packetOp
  rw [← he]
  exact selected_loss hv.pos hq hp hα w (hb i) ht

end BulkNet

end Holsm
