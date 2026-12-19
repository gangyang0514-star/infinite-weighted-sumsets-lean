import Mathlib

/-!
# Coefficient estimates for the two density conclusions

The arguments use a probability space of sets, with probability δ of
containing each positive integer, and invariance of the relevant pair or
Schur probabilities under dilation. The usual condition δ > 1/2 for the
diagonal arises from Mantel's bound. No independence is assumed.
-/

open Filter MeasureTheory Finset
open scoped Classical
noncomputable section
namespace BLMS

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Off a small exceptional set the multiplicity bound B controls the
average of a finite family of events with equal probabilities. -/
private theorem mass_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ι : Type*} (s : Finset ι) (f : ι → Set Ω)
    (hf : ∀ i ∈ s, MeasurableSet (f i)) (δ : ℝ)
    (hd : ∀ i ∈ s, μ.real (f i) = δ) (bad : Set Ω) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ ω ∉ bad, ((s.filter (fun i => ω ∈ f i)).card : ℝ) ≤ B) :
    (s.card : ℝ) * δ ≤ B + (s.card : ℝ) * μ.real bad := by
  let V := toMeasurable μ bad
  have hV : MeasurableSet V := measurableSet_toMeasurable μ bad
  have hEq : μ.real V = μ.real bad := by simp [V, measureReal_def]
  let g (i : ι) := (f i).indicator (fun _ => (1 : ℝ))
  have hg : ∀ i ∈ s, Integrable (g i) μ :=
    fun i hi => (integrable_const _).indicator (hf i hi)
  have hi (i : ι) (him : i ∈ s) : ∫ ω, g i ω ∂μ = δ := by
    unfold g
    rw [integral_indicator_const _ (hf i him), smul_eq_mul, mul_one, hd i him]
  let b := V.indicator (fun _ => (s.card : ℝ))
  have hb : Integrable b μ := (integrable_const _).indicator hV
  have hlo : (fun ω => ∑ i ∈ s, g i ω) ≤ (fun ω => B + b ω) := by
    intro ω
    simp only [g, b, Set.indicator_apply, Finset.sum_boole]
    split_ifs with hv
    · have hle : ((s.filter (fun i => ω ∈ f i)).card : ℝ) ≤ (s.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_filter_le ..)
      linarith
    · rw [add_zero]
      exact h ω fun hw => hv (subset_toMeasurable μ bad hw)
  have H := integral_mono (integrable_finsetSum s hg) ((integrable_const B).add hb) hlo
  change (∫ ω, ∑ i ∈ s, g i ω ∂μ) ≤ ∫ ω, B + b ω ∂μ at H
  rw [integral_finsetSum s hg, Finset.sum_congr rfl hi, Finset.sum_const, nsmul_eq_mul,
    integral_add (integrable_const B) hb, integral_const, probReal_univ, one_smul] at H
  unfold b at H
  rw [integral_indicator_const _ hV, hEq, smul_eq_mul, mul_comm (μ.real bad)] at H
  exact H

private def HasAverage (p : ℕ → ℕ → ℝ) (q : ℕ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    c*N ≤ ∑ m ∈ (Finset.Icc 1 N).filter (fun m => 2*q ∣ m), p 1 m

/-- A finite obstruction to simultaneous scarcity among affine maps yields a
positive lower bound on the interval averages. -/
private theorem bad_maps {p : ℕ → ℕ → ℝ} {q : ℕ}
    (hnn : ∀ m : ℕ, 0 < m → 0 ≤ p 1 m) (hbad : ¬ HasAverage p q)
    {ε : ℝ} (he : 0 < ε) (M : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∀ u v : ℕ, 0 < u → u ≤ M → 2*q ∣ u →
      v ≤ M → 2*q ∣ v → p 1 (u*n+v) < ε := by
  by_contra! h
  let J := (Icc 1 M).filter (fun u => 2*q ∣ u)
  let K := (Icc 0 M).filter (fun v => 2*q ∣ v)
  let S := J ×ˢ K
  obtain ⟨u, v, hu, hu', hud, hv', hvd, _⟩ := h 1 (by decide)
  have hs : 0 < S.card := card_pos.mpr ⟨(u,v), by
    simp [S,J,K,hu',hud,hv',hvd,show 1 ≤ u by omega]⟩
  let C := M+M+1
  have hc : 0 < C := by unfold C; omega
  apply hbad
  refine ⟨ε / (2 * (C:ℝ) * (S.card:ℝ)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop C] with N hN
  let T := (Icc 1 N).filter (fun m => 2*q ∣ m)
  let I := Icc 1 (N/C)
  let L (t : ℕ × ℕ) (n : ℕ) := t.1 * n + t.2
  have hL (t : ℕ × ℕ) (ht : t ∈ S) (n : ℕ) (hn : n ∈ I) : L t n ∈ T := by
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    have hu := mem_Icc.mp (mem_filter.mp ha).1
    have hv := mem_Icc.mp (mem_filter.mp hb).1
    have hi := mem_Icc.mp hn
    have hp := Nat.mul_pos (show 0 < t.1 by omega) (show 0 < n by omega)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by unfold L; omega, ?_⟩,
      dvd_add (dvd_mul_of_dvd_left (mem_filter.mp ha).2 n) (mem_filter.mp hb).2⟩
    calc
      L t n ≤ (t.1+t.2)*n := by
        rw [add_mul]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hi.1) _
      _ ≤ C*(N/C) := Nat.mul_le_mul (by unfold C; omega) hi.2
      _ ≤ N := Nat.mul_div_le _ _
  have h1 (n : ℕ) (hn : n ∈ I) : ε ≤ ∑ t ∈ S, p 1 (L t n) := by
    obtain ⟨a,b,ha,ha',had,hb',hbd,hab⟩ := h n (mem_Icc.mp hn).1
    have hm : (a,b) ∈ S := by simp [S,J,K,show 1 ≤ a by omega,ha',had,hb',hbd]
    exact hab.trans (single_le_sum (f := fun t => p 1 (L t n))
      (fun t ht => hnn _ (mem_Icc.mp (mem_filter.mp (hL t ht n hn)).1).1) hm)
  have h2 (t : ℕ × ℕ) (ht : t ∈ S) :
      (∑ n ∈ I, p 1 (L t n)) ≤ ∑ m ∈ T, p 1 m := by
    have ht' := (mem_Icc.mp (mem_filter.mp (mem_product.mp ht).1).1).1
    have hinj : Set.InjOn (L t) ↑I := by
      intro i hi j hj hEq
      exact Nat.eq_of_mul_eq_mul_left ht' (Nat.add_right_cancel hEq)
    rw [← Finset.sum_image hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (by
      intro m hm
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
      exact hL t ht n hn)
      (fun m hm _ => hnn _ (mem_Icc.mp (mem_filter.mp hm).1).1)
  have h3 : (↑(N/C) : ℝ)*ε ≤ (S.card:ℝ)*(∑ m ∈ T, p 1 m) := by
    have hh := Finset.sum_le_sum h1
    rw [Finset.sum_comm (s := I) (t := S)] at hh
    have hh := hh.trans (Finset.sum_le_sum h2)
    simpa [I,Nat.card_Icc,nsmul_eq_mul] using hh
  have h4 : N ≤ 2*C*(N/C) := by
    have h5 := Nat.mod_lt N hc
    have h6 := Nat.div_add_mod N C
    have h7 : C ≤ C * (N/C) := Nat.le_mul_of_pos_right _ ((Nat.le_div_iff_mul_le hc).mpr (by simpa))
    rw [mul_assoc]
    omega
  have h4' : (N:ℝ) ≤ 2 * C * (↑(N/C) : ℝ) := by exact_mod_cast h4
  change ε / _ * _ ≤ ∑ m ∈ T, p 1 m
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ε * (2*C*(↑(N/C) : ℝ)) := mul_le_mul_of_nonneg_left h4' he.le
    _ = 2*C*((↑(N/C) : ℝ)*ε) := by ring
    _ ≤ 2*C*((S.card:ℝ)*(∑ m ∈ T, p 1 m)) := by gcongr
    _ = _ := by ring

private theorem sparse_pairs {q : ℕ} (hq : 0 < q)
    (p : ℕ → ℕ → ℝ) (hd : ∀ u a b : ℕ, 0 < u → 0 < a → 0 < b →
      p (u*a) (u*b) = p a b) (hnn : ∀ m : ℕ, 0 < m → 0 ≤ p 1 m)
    (hbad : ¬ HasAverage p q) {ε : ℝ} (he : 0 < ε) (n : ℕ) :
    ∃ s : Finset ℕ, s.card = n ∧ (∀ x ∈ s, 0 < x) ∧
      ∀ x ∈ s, ∀ y ∈ s, x < y → p x y < ε := by
  induction n with
  | zero => exact ⟨∅, by simp⟩
  | succ n ih =>
    obtain ⟨s,hs,hpos,hpair⟩ := ih
    let t := s.sup id
    let D := 2*q*(t+1).factorial
    have hD : 0 < D := Nat.mul_pos (by omega) (Nat.factorial_pos _)
    have htop : t < D :=
      lt_of_lt_of_le (Nat.lt_succ_self _)
        ((Nat.self_le_factorial _).trans (Nat.le_mul_of_pos_left _ (by omega)))
    obtain ⟨m,hm,hM⟩ := bad_maps hnn hbad he D
    let w := D*m
    have hw : ∀ x ∈ s, x < w := by
      intro x hx
      exact lt_of_le_of_lt (Finset.le_sup (f := id) hx)
        (htop.trans_le (Nat.le_mul_of_pos_right D hm))
    have hw' : w ∉ s := fun h => lt_irrefl _ (hw w h)
    refine ⟨insert w s, by rw [card_insert_of_notMem hw',hs], ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|h
      · exact Nat.mul_pos hD hm
      exact hpos _ h
    intro x hx y hy hxy
    have hyw : y ≤ w := (mem_insert.mp hy).elim Eq.le (fun h => (hw _ h).le)
    have hx' := (mem_insert.mp hx).resolve_left (by omega)
    rcases mem_insert.mp hy with rfl|hy'
    · have hxt : x ≤ t := Finset.le_sup (f := id) hx'
      have hx0 := hpos x hx'
      obtain ⟨u,hu⟩ := Nat.dvd_factorial hx0 (show x ≤ t+1 by omega)
      let v := 2*q*u
      have hv : D = x*v := by unfold D v; rw [hu]; ring
      have hv0 : 0 < v := Nat.pos_of_mul_pos_left (hv ▸ hD : 0 < x*v)
      have hvD : v ≤ D := hv.symm ▸ Nat.le_mul_of_pos_left _ hx0
      have hv' := hM v 0 hv0 hvD (dvd_mul_right ..) (by omega) (dvd_zero _)
      rw [Nat.add_zero] at hv'
      have heq : p x w = p 1 (v*m) := by
        have hh := hd x 1 (v*m) hx0 (by decide) (by positivity)
        simpa only [w, hv, Nat.mul_one, Nat.mul_assoc] using hh
      exact heq ▸ hv'
    exact hpair _ hx' _ hy' hxy

/-- Positive marginal density forces a positive average of the double
intersection probabilities along the prescribed multiples. -/
theorem double_average (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℕ → Set Ω) (hE : ∀ n : ℕ, 0 < n → MeasurableSet (E n))
    (δ : ℝ) (hδ : 0 < δ) (hm : ∀ n : ℕ, 0 < n → μ.real (E n) = δ)
    (p : ℕ → ℕ → ℝ) (hp : ∀ a b : ℕ, 0 < a → 0 < b →
      p a b = μ.real (E a ∩ E b))
    (hd : ∀ u a b : ℕ, 0 < u → 0 < a → 0 < b → p (u*a) (u*b) = p a b)
    (q : ℕ) (hq : 0 < q) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c*N ≤ ∑ m ∈ (Finset.Icc 1 N).filter (fun m => 2*q ∣ m), p 1 m := by
  change HasAverage p q
  by_contra hbad
  have hnn (m : ℕ) (hm0 : 0 < m) : 0 ≤ p 1 m := by
    rw [hp 1 m (by decide) hm0]
    exact measureReal_nonneg
  obtain ⟨n,hn⟩ := exists_nat_gt (2/δ)
  have hnδ := (div_lt_iff₀ hδ).mp hn
  let ε : ℝ := 1 / ((n : ℝ)^3+1)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨s,hs,hpos,hpair⟩ := sparse_pairs hq p hd hnn hbad he n
  let A (z : ℕ × ℕ) : Set Ω := if z.1 < z.2 then E z.1 ∩ E z.2 else ∅
  let bad := ⋃ z ∈ s ×ˢ s, A z
  have hb : μ.real bad ≤ (n:ℝ)*n*ε := by
    have hb' (z : ℕ × ℕ) (hz : z ∈ s ×ˢ s) : μ.real (A z) ≤ ε := by
      obtain ⟨hx,hy⟩ := mem_product.mp hz
      unfold A
      split_ifs with h
      · rw [← hp _ _ (hpos _ hx) (hpos _ hy)]
        exact (hpair _ hx _ hy h).le
      · simpa using he.le
    exact (measureReal_biUnion_finset_le (μ := μ) (s ×ˢ s) A).trans
      ((Finset.sum_le_sum hb').trans (by simp [nsmul_eq_mul,hs]))
  have hmass := mass_bound μ s E (fun i hi => hE _ (hpos i hi)) δ
    (fun i hi => hm _ (hpos i hi)) bad 1 (by norm_num) (by
      intro ω hw
      norm_cast
      apply Finset.card_le_one.mpr
      intro x hx y hy
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      rcases lt_trichotomy x y with lt | eq | gt
      · exact False.elim (hw (Set.mem_iUnion₂.mpr ⟨(x,y), mem_product.mpr ⟨hx,hy⟩,
          by simpa [A,lt] using And.intro hx' hy'⟩))
      · exact eq
      · exact False.elim (hw (Set.mem_iUnion₂.mpr ⟨(y,x), mem_product.mpr ⟨hy,hx⟩,
          by simpa [A,gt] using And.intro hy' hx'⟩)))
  rw [hs] at hmass
  have hsmall : (n:ℝ) * μ.real bad ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans ?_
    unfold ε
    rw [← mul_assoc, ← pow_three, ← mul_div_assoc, mul_one]
    exact (div_le_one (by positivity)).mpr (by linarith)
  linarith

/-- The ordered edge count of a triangle-free graph is at most n²/2.
We compare the degrees inside and outside the neighbourhood of a
maximum-degree vertex. -/
private theorem ordered_mantel (s : Finset ℕ) (F : ℕ → ℕ → Prop)
    (hsymm : ∀ x y, F x y → F y x) (hne : ∀ x y, F x y → x ≠ y)
    (hfree : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x < y → y < z →
      F x y → F y z → F x z → False) :
    (((s ×ˢ s).filter (fun z => F z.1 z.2)).card : ℝ) ≤ (s.card:ℝ)^2 / 2 := by
  by_cases hs : s.Nonempty
  · let N (x : ℕ) := s.filter (F x)
    let d (x : ℕ) : ℝ := (N x).card
    obtain ⟨a,ha,ham⟩ := s.exists_max_image d hs
    have hn : N a ⊆ s := filter_subset _ _
    have hc : ((s \ N a).card : ℝ) = (s.card:ℝ)-d a := by
      rw [card_sdiff_of_subset hn,Nat.cast_sub (card_le_card hn)]
    have hsmall (b : ℕ) (hb : b ∈ N a) : d b ≤ (s.card:ℝ)-d a := by
      rw [← hc]
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro c hc'
      obtain ⟨hb,hab⟩ := mem_filter.mp hb
      obtain ⟨hc,hbc⟩ := mem_filter.mp hc'
      refine mem_sdiff.mpr ⟨hc,?_⟩
      intro hcN
      have hac := (mem_filter.mp hcN).2
      have hba := hsymm _ _ hab
      have hcb := hsymm _ _ hbc
      have hca := hsymm _ _ hac
      rcases lt_or_gt_of_ne (hne a b hab) with h | h
      · rcases lt_or_gt_of_ne (hne b c hbc) with h' | h'
        · exact hfree a ha b hb c hc h h' hab hbc hac
        rcases lt_or_gt_of_ne (hne a c hac) with h'' | h''
        · exact hfree a ha c hc b hb h'' h' hac hcb hab
        exact hfree c hc a ha b hb h'' h hca hab hcb
      rcases lt_or_gt_of_ne (hne a c hac) with h' | h'
      · exact hfree b hb a ha c hc h h' hba hac hbc
      rcases lt_or_gt_of_ne (hne b c hbc) with h'' | h''
      · exact hfree b hb c hc a ha h'' h' hbc hca hba
      exact hfree c hc b hb a ha h'' h hcb hba hca
    have hleft : (∑ b ∈ s \ N a, d b) ≤ ((s.card:ℝ)-d a)*d a := by
      rw [← hc, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun b hb => ham b (mem_sdiff.mp hb).1
    have hright : (∑ b ∈ N a, d b) ≤ d a*((s.card:ℝ)-d a) := by
      change _ ≤ ((N a).card:ℝ)*_
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ hsmall
    have heq : (((s ×ˢ s).filter (fun z => F z.1 z.2)).card : ℝ) =
        ∑ b ∈ s, d b := by
      rw [← Finset.sum_boole, Finset.sum_product]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_boole (F b) _
    rw [heq, ← sum_sdiff hn]
    nlinarith [sq_nonneg ((s.card:ℝ)-2*d a)]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- Sparse ratio triangles. The induction follows the factorial
construction in Weighted's proof of the colouring theorem. -/
private lemma sparse_triangles {q : ℕ} (hq : 0 < q) (p : ℕ → ℕ → ℝ)
    (hnn : ∀ m : ℕ, 0 < m → 0 ≤ p 1 m)
    (hbad : ¬ HasAverage p q) {η : ℝ} (he : 0 < η)
    (N : ℕ) :
    ∃ s : Finset ℕ, s.card = N ∧
      ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x < y → y < z →
        ∃ m : ℕ, 0 < m ∧ 2*q ∣ m ∧ z-y = m*(y-x) ∧ p 1 m < η := by
  induction N with
  | zero => exact ⟨∅, by simp⟩
  | succ N ih =>
    obtain ⟨s, hsize, hs⟩ := ih
    let t := s.sup id
    let D := 2*q*t.factorial
    have hD : 0 < D := Nat.mul_pos (by omega) (Nat.factorial_pos _)
    have hmax : ∀ x ∈ s, x ≤ t := fun _ hx => Finset.le_sup (f := id) hx
    obtain ⟨n, _, hn⟩ := bad_maps hnn hbad he (D+t)
    let w := t+D*n+D
    have htw : t < w := by unfold w; omega
    have hw : w ∉ s := fun h => (not_le.mpr htw) (hmax w h)
    refine ⟨insert w s, by rw [card_insert_of_notMem hw, hsize], ?_⟩
    intro x hx y hy z hz hxy hyz
    have hzw : z ≤ w := by
      rcases mem_insert.mp hz with he | he
      · exact he.le
      · exact le_trans (hmax _ he) htw.le
    have hx' := (mem_insert.mp hx).resolve_left (by omega)
    have hy' := (mem_insert.mp hy).resolve_left (by omega)
    rcases mem_insert.mp hz with rfl | hz'
    · have hyt := hmax y hy'
      have hax : 0 < y-x := by omega
      obtain ⟨r, hr⟩ := Nat.dvd_factorial hax (show y-x ≤ t by omega)
      let u := 2*q*r
      have hu : D = u*(y-x) := by
        unfold D u
        rw [hr]
        ring
      have hup : 0 < u := Nat.pos_of_mul_pos_right (hu ▸ hD : 0 < u*(y-x))
      have hud : 2*q ∣ u := dvd_mul_right _ _
      have hub := Nat.le_mul_of_pos_right u hax
      obtain ⟨b, hbd, hb⟩ : ∃ b, 2*q ∣ b ∧ t-y = b*(y-x) := by
        rcases hyt.eq_or_lt with he | he
        · exact ⟨0, dvd_zero _, by rw [he, Nat.sub_self, zero_mul]⟩
        · have ht : t ∈ s := by
            obtain ⟨i, hi, hi'⟩ := s.exists_mem_eq_sup ⟨x,hx'⟩ id
            change t = i at hi'
            exact hi'.symm ▸ hi
          obtain ⟨b, _, hbd, hb, _⟩ := hs x hx' y hy' t ht hxy he
          exact ⟨b,hbd,hb⟩
      have hbb := Nat.le_mul_of_pos_right b hax
      have hvd := dvd_add hud hbd
      refine ⟨u*n+(u+b), by omega, dvd_add (dvd_mul_of_dvd_left hud n) hvd, ?_,
        hn u (u+b) hup (by omega) hud (by omega) hvd⟩
      calc
        _ = (t-y) + D*n + D := by unfold w; omega
        _ = _ := by rw [hb, hu]; ring
    · exact hs x hx' y hy' z hz' hxy hyz


/-- Above 1/2 the average remains positive after requiring the third
event at the sum of the two indices. -/
theorem triple_average (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℕ → Set Ω) (hE : ∀ n : ℕ, 0 < n → MeasurableSet (E n))
    (δ : ℝ) (hδ : 1/2 < δ) (hm : ∀ n : ℕ, 0 < n → μ.real (E n) = δ)
    (p : ℕ → ℕ → ℝ) (hp : ∀ a b : ℕ, 0 < a → 0 < b →
      p a b = μ.real ((E a ∩ E b) ∩ E (a+b)))
    (hd : ∀ u a b : ℕ, 0 < u → 0 < a → 0 < b → p (u*a) (u*b) = p a b)
    (q : ℕ) (hq : 0 < q) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c*N ≤ ∑ m ∈ (Finset.Icc 1 N).filter (fun m => 2*q ∣ m), p 1 m := by
  change HasAverage p q
  by_contra hbad
  have hnn (m : ℕ) (hm0 : 0 < m) : 0 ≤ p 1 m := by
    rw [hp 1 m (by decide) hm0]
    exact measureReal_nonneg
  obtain ⟨n,hn⟩ := exists_nat_gt (δ/(δ-1/2))
  have hnδ := (div_lt_iff₀ (show 0 < δ-1/2 by linarith)).mp hn
  have hn0 : 0 < n := by
    by_contra! hn'
    have hzero : n = 0 := by omega
    rw [hzero, Nat.cast_zero, zero_mul] at hnδ
    linarith
  let L : ℝ := ((n*n-n:ℕ) : ℝ)
  have hL : L = (n:ℝ)*n-n := by
    unfold L
    rw [Nat.cast_sub (Nat.le_mul_of_pos_right n hn0),Nat.cast_mul]
  let gap : ℝ := L*δ - (n:ℝ)^2 / 2
  have hgap : 0 < gap := by
    unfold gap
    rw [hL]
    nlinarith [mul_lt_mul_of_pos_left hnδ (show 0 < (n:ℝ) by positivity)]
  have hLn : 0 ≤ L := by unfold L; positivity
  let ε := gap / (1 + L*(n:ℝ)^3)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨s,hs,htri⟩ := sparse_triangles hq p hnn hbad he n
  let A (z : ℕ × ℕ × ℕ) : Set Ω :=
    if z.1 < z.2.1 ∧ z.2.1 < z.2.2 then
      (E (z.2.1-z.1) ∩ E (z.2.2-z.2.1)) ∩ E (z.2.2-z.1)
    else ∅
  let T := s ×ˢ s ×ˢ s
  let bad := ⋃ z ∈ T, A z
  have hb : μ.real bad ≤ (n:ℝ)^3 * ε := by
    have hb' (u : ℕ × ℕ × ℕ) (hu : u ∈ T) : μ.real (A u) ≤ ε := by
      obtain ⟨x,y,z⟩ := u
      simp only [T, mem_product] at hu
      simp only [A]
      split_ifs with h
      · obtain ⟨hxy,hyz⟩ := h
        obtain ⟨m,hm0,_,hmy,hp'⟩ := htri x hu.1 y hu.2.1 z hu.2.2 hxy hyz
        have hrel : p (y-x) (z-y) = p 1 m := by
          have heq := hd (y-x) 1 m (by omega) (by decide) hm0
          rw [Nat.mul_one, Nat.mul_comm (y-x),← hmy] at heq
          exact heq
        rw [hp (y-x) (z-y) (by omega) (by omega),
          show y-x+(z-y) = z-x by omega] at hrel
        exact hrel.le.trans hp'.le
      · simpa using he.le
    refine (measureReal_biUnion_finset_le (μ := μ) T A).trans
      ((Finset.sum_le_sum hb').trans ?_)
    simp [T,nsmul_eq_mul,hs,pow_succ,mul_assoc]
  let f (z : ℕ × ℕ) := E (Nat.dist z.1 z.2)
  have hf : ∀ z ∈ s.offDiag, MeasurableSet (f z) :=
    fun z hz => hE _ (Nat.dist_pos_of_ne (mem_offDiag.mp hz).2.2)
  have hm' : ∀ z ∈ s.offDiag, μ.real (f z) = δ :=
    fun z hz => hm _ (Nat.dist_pos_of_ne (mem_offDiag.mp hz).2.2)
  have hmass := mass_bound μ s.offDiag f hf δ hm' bad ((n:ℝ)^2/2) (by positivity) (by
    intro ω hw
    let F (x y : ℕ) := x ≠ y ∧ ω ∈ E (Nat.dist x y)
    have hsymm : ∀ x y, F x y → F y x := by
      rintro x y ⟨hne,he'⟩
      exact ⟨hne.symm, by rwa [Nat.dist_comm]⟩
    have hfree : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x < y → y < z →
        F x y → F y z → F x z → False := by
      rintro x hx y hy z hz hxy hyz ⟨_,ha⟩ ⟨_,hb'⟩ ⟨_,hc⟩
      rw [Nat.dist_eq_sub_of_le hxy.le] at ha
      rw [Nat.dist_eq_sub_of_le hyz.le] at hb'
      rw [Nat.dist_eq_sub_of_le (hxy.trans hyz).le] at hc
      apply hw
      apply Set.mem_iUnion₂.mpr
      exact ⟨(x,y,z),by simp [T,hx,hy,hz],
        by simpa [A,hxy,hyz] using And.intro (And.intro ha hb') hc⟩
    have hi := ordered_mantel s F hsymm (fun _ _ h => h.1) hfree
    rw [hs] at hi
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hi
    intro z hz
    obtain ⟨hz,hw'⟩ := mem_filter.mp hz
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hz
    exact (@Finset.mem_filter (ℕ × ℕ) (fun a => F a.1 a.2)
      (fun a => Classical.propDecidable _) _ _).mpr ⟨mem_product.mpr ⟨hx,hy⟩,hne,hw'⟩)
  rw [offDiag_card, hs] at hmass
  change L*δ ≤ (n:ℝ)^2/2 + L*μ.real bad at hmass
  have hsmall : L * μ.real bad < gap := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb hLn)
    rw [← mul_assoc]
    have heq : (1 + L*(n:ℝ)^3)*ε = gap := mul_div_cancel₀ _ (by positivity)
    linarith
  unfold gap at hsmall
  linarith

end BLMS
end

/-!
The coprimality reduction in the proof of Theorem 1.3.
We separate pairs by their greatest common divisor. Large divisors are
estimated by a telescoping sum, uniformly for rectangular ranges.
-/

namespace BLMS

open Finset

/-- The admissible pairs before imposing coprimality. -/
def pairs (H N : ℕ) :=
  ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 N)).filter (fun z => z.1 < z.2 ∧ z.1 + z.2 ≤ N)

/-- The admissible coprime pairs. -/
def primitive (H N : ℕ) :=
  (pairs H N).filter (fun z => Nat.Coprime z.1 z.2)

namespace GCDReduction

def layer (H N g : ℕ) :=
  (pairs H N).filter (fun z => Nat.gcd z.1 z.2 = g)

def reduce (g : ℕ) (z : ℕ × ℕ) := (z.1 / g, z.2 / g)

variable {H N g : ℕ} {p : ℕ → ℕ → ℝ}

theorem reduction {z : ℕ × ℕ} (hz : z ∈ layer H N g) :
    reduce g z ∈ primitive H N ∧
    reduce g z ∈ Icc 1 (H/g) ×ˢ Icc 1 (N/g) ∧
    g * (reduce g z).1 = z.1 ∧ g * (reduce g z).2 = z.2 := by
  simp only [layer, pairs, mem_filter, mem_product, mem_Icc] at hz
  rcases hz with ⟨⟨⟨⟨hla,hua⟩,⟨hlb,hub⟩⟩,hlt,hadd⟩,hgcd⟩
  have hg : 0 < g := hgcd ▸ Nat.gcd_pos_of_pos_left z.2 hla
  have ha : g ∣ z.1 := hgcd ▸ Nat.gcd_dvd_left z.1 z.2
  have hb : g ∣ z.2 := hgcd ▸ Nat.gcd_dvd_right z.1 z.2
  have hpa := Nat.div_pos (Nat.le_of_dvd hla ha) hg
  have hpb := Nat.div_pos (Nat.le_of_dvd hlb hb) hg
  have hlt' : z.1 / g < z.2 / g := by
    rw [Nat.div_lt_iff_lt_mul hg, Nat.div_mul_cancel hb]
    exact hlt
  have hca := Nat.div_le_self z.1 g
  have hcb := Nat.div_le_self z.2 g
  have hc : (z.1 / g).Coprime (z.2 / g) := by
    rw [← hgcd]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hla)
  simp only [reduce, primitive, pairs, mem_filter, mem_product, mem_Icc]
  exact ⟨⟨⟨⟨⟨hpa,hca.trans hua⟩,⟨hpb,hcb.trans hub⟩⟩,hlt',
    (Nat.add_le_add hca hcb).trans hadd⟩,hc⟩,
    ⟨⟨hpa,Nat.div_le_div_right hua⟩,⟨hpb,Nat.div_le_div_right hub⟩⟩,
    Nat.mul_div_cancel' ha, Nat.mul_div_cancel' hb⟩

theorem injective : Set.InjOn (reduce g) ↑(layer H N g) := by
  intro x hx y hy he
  have hx' := (reduction hx).2.2
  have hy' := (reduction hy).2.2
  rw [he] at hx'
  exact Prod.ext (hx'.1.symm.trans hy'.1) (hx'.2.symm.trans hy'.2)

theorem layer_le_primitive (hn : ∀ a b, 0 ≤ p a b)
    (hd : ∀ u a b : ℕ, 0 < u → p (u*a) (u*b) = p a b) (hg : 0 < g) :
    ∑ z ∈ layer H N g, p z.1 z.2 ≤ ∑ z ∈ primitive H N, p z.1 z.2 := by
  have hsub : (layer H N g).image (reduce g) ⊆ primitive H N := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (reduction hx).1
  calc
    _ = ∑ w ∈ (layer H N g).image (reduce g), p w.1 w.2 := by
      rw [sum_image injective]
      refine sum_congr rfl fun z hz => ?_
      obtain ⟨ha, hb⟩ := (reduction hz).2.2
      exact (show p (g * (reduce g z).1) (g * (reduce g z).2) = p z.1 z.2 by
        rw [ha, hb]).symm.trans (hd _ _ _ hg)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hn _ _)

theorem layer_le_box (hu : ∀ a b, p a b ≤ 1) :
    ∑ z ∈ layer H N g, p z.1 z.2 ≤ (H : ℝ) * N / (g : ℝ)^2 := by
  have hc : (layer H N g).card ≤ H/g * (N/g) := by
    have h : (layer H N g).card ≤ (Icc 1 (H/g) ×ˢ Icc 1 (N/g)).card :=
      card_le_card_of_injOn (reduce g) (fun _ hz => (reduction hz).2.1) injective
    simpa [card_product, Nat.card_Icc] using h
  calc
    _ ≤ (layer H N g).card • (1 : ℝ) := sum_le_card_nsmul _ _ _ (fun z _ => hu _ _)
    _ = ((layer H N g).card : ℝ) := by simp
    _ ≤ ((H/g : ℕ) : ℝ) * ((N/g : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ ((H : ℝ) / g) * ((N : ℝ) / g) :=
      mul_le_mul Nat.cast_div_le Nat.cast_div_le (by positivity) (by positivity)
    _ = _ := by rw [div_mul_div_comm, sq]

/-- Each term is at most the difference of two consecutive reciprocals. -/
theorem tail {G K : ℕ} (hG : 0 < G) (hK : G+1 ≤ K) (hu : ∀ a b, p a b ≤ 1) :
    ∑ g ∈ Ico (G+1) K, ∑ z ∈ layer H N g, p z.1 z.2 ≤ (H : ℝ) * N / G := by
  let X := (H : ℝ) * N
  have hx : 0 ≤ X := by unfold X; positivity
  let f (n : ℕ) := -(X / ((n : ℝ) - 1))
  calc
    _ ≤ ∑ i ∈ Ico (G+1) K, (f (i+1) - f i) := by
      refine sum_le_sum (fun i hi => (layer_le_box hu).trans ?_)
      have hi' : 1 < (i : ℝ) := by
        have := (mem_Ico.mp hi).1
        exact_mod_cast (show 1 < i by omega)
      have hi₀ : 0 < (i : ℝ) := by linarith
      have hi₁ : 0 < (i : ℝ) - 1 := by linarith
      change X / (i : ℝ)^2 ≤ f _ - f _
      simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp
      nlinarith
    _ = f K - f (G+1) := sum_Ico_sub f hK
    _ ≤ X / G := by
      have hkp : 0 < (K : ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < K by omega))
      have hn := div_nonneg hx hkp.le
      simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      linarith

theorem split {G : ℕ} (hG : 0 < G) (hn : ∀ a b, 0 ≤ p a b)
    (hu : ∀ a b, p a b ≤ 1)
    (hd : ∀ u a b : ℕ, 0 < u → p (u*a) (u*b) = p a b) :
    ∑ z ∈ pairs H N, p z.1 z.2 ≤
      G * (∑ z ∈ primitive H N, p z.1 z.2) + (H : ℝ) * N / G := by
  let K := H + G + 1
  let w (g : ℕ) := ∑ z ∈ layer H N g, p z.1 z.2
  have hK : G+1 ≤ K := by unfold K; omega
  have hm : ∀ z ∈ pairs H N, Nat.gcd z.1 z.2 ∈ Ico 1 K := by
    intro z hz
    obtain ⟨ha,hb⟩ := mem_Icc.mp (mem_product.mp (mem_filter.mp hz).1).1
    have hs := Nat.gcd_le_left z.2 (show 0 < z.1 from ha)
    exact mem_Ico.mpr ⟨Nat.gcd_pos_of_pos_left _ ha,by unfold K; omega⟩
  calc
    _ = ∑ g ∈ Ico 1 K, w g :=
      (sum_fiberwise_of_maps_to (g := fun z : ℕ × ℕ => Nat.gcd z.1 z.2)
        hm (fun z => p z.1 z.2)).symm
    _ = (∑ g ∈ Ico 1 (G+1), w g) + ∑ g ∈ Ico (G+1) K, w g :=
      (sum_Ico_consecutive w (by omega : 1 ≤ G+1) hK).symm
    _ ≤ _ := by
      apply add_le_add _ (tail hG hK hu)
      calc
        _ ≤ (Ico 1 (G+1)).card • (∑ z ∈ primitive H N, p z.1 z.2) :=
          sum_le_card_nsmul _ _ _ (fun _ hg => layer_le_primitive hn hd (mem_Ico.mp hg).1)
        _ = _ := by simp [Nat.card_Ico, nsmul_eq_mul]

end GCDReduction

/-- A lower bound on all pairs yields a lower bound on coprime pairs.
The new constant is uniform over both the weight and the rectangle. -/
theorem coprime_reduction : ∀ c : ℝ, 0 < c → ∃ c' : ℝ, 0 < c' ∧
    ∀ p : ℕ → ℕ → ℝ, (∀ a b, 0 ≤ p a b) → (∀ a b, p a b ≤ 1) →
    (∀ u a b : ℕ, 0 < u → p (u*a) (u*b) = p a b) →
    ∀ H N : ℕ, c*H*N ≤ ∑ z ∈ pairs H N, p z.1 z.2 →
      c'*H*N ≤ ∑ z ∈ primitive H N, p z.1 z.2 := by
  intro c hc
  obtain ⟨G,hG⟩ := exists_nat_gt (2/c)
  have hg : 0 < (G : ℝ) := lt_trans (by positivity) hG
  have hg' : 0 < G := by exact_mod_cast hg
  refine ⟨c/(2*G), by positivity, ?_⟩
  intro p hn hu hd H N h
  have hs := h.trans (GCDReduction.split hg' hn hu hd)
  have hsmall : (H : ℝ) * N / G ≤ (c/2) * (H*N) := by
    have hhalf : 1 / (G : ℝ) ≤ c / 2 := by
      rw [div_le_div_iff₀ hg (by norm_num)]
      rw [div_lt_iff₀ hc] at hG
      linarith
    simpa only [one_div, div_eq_mul_inv, mul_one, one_mul, mul_comm, mul_left_comm, mul_assoc]
      using mul_le_mul_of_nonneg_right hhalf (show (0 : ℝ) ≤ H*N by positivity)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [hs,hsmall]

end BLMS

/-!
# Rectangular lower bounds for dilation-invariant laws

We use the finite sum-free theorem of Eberhard, Green and Manners as an explicit
hypothesis. No quantitative removal lemma is needed for the nonuniform bound.
-/
namespace BLMS
open Filter MeasureTheory Finset Topology
open scoped Classical
noncomputable section

/-- The finite sum-free input, allowing equal summands. -/
def EGM : Prop := ∀ α : ℝ, 1/3 < α → ∃ D : Finset ℕ, D.Nonempty ∧
  (∀ x ∈ D, 0 < x) ∧ ∀ A : Finset ℕ, A ⊆ D → (∀ x ∈ A, ∀ y ∈ A, x+y ∉ A) →
    (A.card : ℝ) ≤ α*D.card

namespace Rect
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def bit (A : Set Ω) (ω : Ω) : ℝ := if ω ∈ A then 1 else 0

omit [MeasurableSpace Ω] in
lemma bit_nonneg (A : Set Ω) (ω : Ω) : 0 ≤ bit A ω := by
  unfold bit
  split <;> norm_num

omit [MeasurableSpace Ω] in
lemma bit_eq (A : Set Ω) : bit A = A.indicator 1 := by
  ext ω
  simp [bit, Set.indicator]

lemma int_bit {A : Set Ω} (h : MeasurableSet A) : Integrable (bit A) μ := by
  rw [bit_eq]
  exact (integrable_const (1 : ℝ)).indicator h

omit [IsProbabilityMeasure μ] in
lemma avg_bit {A : Set Ω} (h : MeasurableSet A) :
    ∫ ω, bit A ω ∂μ = μ.real A := by
  rw [bit_eq, integral_indicator_one h]

def window (E : ℕ → Set Ω) (n K : ℕ) : Set Ω :=
  ⋃ i ∈ Icc 1 K, ⋃ j ∈ Icc 1 K, ⋃ (_ : i+j ≤ K),
    (E (n*i) ∩ E (n*j)) ∩ E (n*(i+j))

omit [MeasurableSpace Ω] in
lemma mem_window {E : ℕ → Set Ω} {ω : Ω} {n K : ℕ} :
    ω ∈ window E n K ↔ ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i+j ≤ K ∧
      ω ∈ E (n*i) ∧ ω ∈ E (n*j) ∧ ω ∈ E (n*(i+j)) := by
  simp only [window, Set.mem_iUnion, mem_Icc, Set.mem_inter_iff, exists_prop]
  constructor
  · rintro ⟨i,⟨hi,_⟩,j,⟨hj,_⟩,h,⟨a,b⟩,c⟩
    exact ⟨i,j,hi,hj,h,a,b,c⟩
  · rintro ⟨i,j,hi,hj,h,a,b,c⟩
    exact ⟨i,⟨hi,by omega⟩,j,⟨hj,by omega⟩,h,⟨a,b⟩,c⟩

lemma window_meas {E : ℕ → Set Ω} (hE : ∀ k, 0 < k → MeasurableSet (E k))
    {n : ℕ} (hn : 0 < n) (K : ℕ) : MeasurableSet (window E n K) := by
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun hi =>
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun hj =>
      MeasurableSet.iUnion fun _ => ?_
  have hi' : 0 < i := (mem_Icc.mp hi).1
  have hj' : 0 < j := (mem_Icc.mp hj).1
  exact ((hE _ (by positivity)).inter (hE _ (by positivity))).inter (hE _ (by positivity))

def event (E : ℕ → Set Ω) : Set Ω := ⋃ K, window E 1 K

omit [MeasurableSpace Ω] in
lemma mem_event {E : ℕ → Set Ω} {ω : Ω} :
    ω ∈ event E ↔ ∃ i j : ℕ, 0 < i ∧ 0 < j ∧
      ω ∈ E i ∧ ω ∈ E j ∧ ω ∈ E (i+j) := by
  simp only [event, Set.mem_iUnion, mem_window, one_mul]
  constructor
  · rintro ⟨_,i,j,hi,hj,_,h⟩
    exact ⟨i,j,hi,hj,h⟩
  · rintro ⟨i,j,hi,hj,h⟩
    exact ⟨i+j,i,j,hi,hj,le_rfl,h⟩

omit [MeasurableSpace Ω] in
lemma window_sub (E : ℕ → Set Ω) {n : ℕ} (hn : 0 < n) (K : ℕ) :
    window E n K ⊆ event E := by
  intro ω hw
  obtain ⟨i,j,hi,hj,_,a,b,c⟩ := mem_window.mp hw
  exact mem_event.mpr ⟨n*i,n*j,by positivity,by positivity,a,b,by rwa [mul_add] at c⟩

omit [MeasurableSpace Ω] in
lemma win_pre {E : ℕ → Set Ω} {u : ℕ} {T : Ω → Ω}
    (h : ∀ n : ℕ, 0 < n → T ⁻¹' E n = E (u*n)) (K : ℕ) :
    T ⁻¹' window E 1 K = window E u K := by
  ext ω
  simp only [Set.mem_preimage, mem_window, one_mul]
  apply exists_congr
  intro i
  apply exists_congr
  intro j
  by_cases hi : 0 < i
  · by_cases hj : 0 < j
    · rw [← h i hi, ← h j hj, ← h (i+j) (by positivity)]
      rfl
    · simp [hj]
  · simp [hi]

def Invar (μ : Measure Ω) (E : ℕ → Set Ω) : Prop :=
  ∀ u : ℕ, 0 < u → ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧
    ∀ n : ℕ, 0 < n → T ⁻¹' E n = E (u*n)

lemma outside_mono {E : ℕ → Set Ω} (hE : ∀ k, 0 < k → MeasurableSet (E k))
    (hinv : Invar μ E) {u : ℕ} (hu : 0 < u) :
    μ.real (E u \ event E) = μ.real (E 1 \ event E) := by
  obtain ⟨T,hT,ht⟩ := hinv u hu
  have hm : MeasurableSet (event E) := MeasurableSet.iUnion (window_meas hE one_pos)
  have hs : T ⁻¹' event E ⊆ event E := by
    rw [event, Set.preimage_iUnion]
    exact Set.iUnion_subset fun k => by rw [win_pre ht]; exact window_sub E hu k
  have h1 := ht 1 one_pos
  rw [mul_one] at h1
  have hn : μ.real (event E \ T ⁻¹' event E) = 0 := by
    rw [measureReal_sdiff hs (hm.preimage hT.measurable),
      hT.measureReal_preimage hm.nullMeasurableSet, sub_self]
  have h2 := hT.measureReal_preimage ((hE 1 one_pos).diff hm).nullMeasurableSet
  rw [Set.preimage_sdiff, h1] at h2
  rw [← h2]
  refine le_antisymm (measureReal_mono (fun _ h => ⟨h.1, fun g => h.2 (hs g)⟩)) ?_
  calc
    _ ≤ μ.real ((E u \ event E) ∪ (event E \ T ⁻¹' event E)) := measureReal_mono (by
      intro ω hw
      by_cases he : ω ∈ event E
      · exact Or.inr ⟨he,hw.2⟩
      · exact Or.inl ⟨hw.1,he⟩)
    _ ≤ _ := (measureReal_union_le _ _).trans (by rw [hn, add_zero])

lemma outside_bound {E : ℕ → Set Ω} (hE : ∀ k, 0 < k → MeasurableSet (E k))
    (hinv : Invar μ E) (hegm : EGM) {α : ℝ} (ha : 1/3 < α) {n : ℕ} (hn : 0 < n) :
    μ.real (E n \ event E) ≤ α * (1 - μ.real (event E)) := by
  obtain ⟨D,hD,hp,hfree⟩ := hegm α ha
  have hm : MeasurableSet (event E) := MeasurableSet.iUnion (window_meas hE one_pos)
  have hi : ∀ d ∈ D, MeasurableSet (E d \ event E) := fun d h => (hE d (hp d h)).diff hm
  have point : ∀ ω, (∑ d ∈ D, bit (E d \ event E) ω) ≤
      (α * D.card) * bit (event E)ᶜ ω := by
    intro ω
    have hcard : (∑ d ∈ D, bit (E d \ event E) ω) =
        ((D.filter (fun d => ω ∈ E d \ event E)).card : ℝ) := by
      refine Eq.trans ?_ (Finset.sum_boole (R := ℝ) (fun d => ω ∈ E d \ event E) D)
      refine sum_congr rfl fun d hd => ?_
      by_cases hh : ω ∈ E d \ event E <;> simp [bit, hh]
    rw [hcard]
    unfold bit
    by_cases hw : ω ∈ event E
    · simp [hw]
    · rw [ite_eq_left (Set.mem_compl hw), mul_one]
      refine hfree _ (filter_subset _ _) ?_
      intro x hx y hy hz
      have a := mem_filter.mp hx
      have b := mem_filter.mp hy
      have c := mem_filter.mp hz
      exact hw (mem_event.mpr ⟨x,y,hp _ a.1,hp _ b.1,a.2.1,b.2.1,c.2.1⟩)
  have av := integral_mono (μ := μ)
    (integrable_finsetSum D (fun d h => int_bit (hi d h)))
    ((int_bit hm.compl).const_mul (α * D.card)) point
  rw [integral_finsetSum D (fun d h => int_bit (hi d h)), integral_const_mul,
    avg_bit hm.compl, measureReal_compl hm, probReal_univ] at av
  have hi' : (∑ d ∈ D, ∫ ω, bit (E d \ event E) ω ∂μ) =
      D.card * μ.real (E n \ event E) := by
    calc
      _ = ∑ _ ∈ D, μ.real (E n \ event E) := by
        refine sum_congr rfl fun d hd => ?_
        exact (avg_bit (hi d hd)).trans
          ((outside_mono hE hinv (hp d hd)).trans (outside_mono hE hinv hn).symm)
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  rw [hi'] at av
  have hcd : (0:ℝ) < D.card := by exact_mod_cast Finset.card_pos.mpr hD
  apply le_of_mul_le_mul_left _ hcd
  linarith

lemma get_window {E : ℕ → Set Ω} (hE : ∀ k, 0 < k → MeasurableSet (E k))
    (hinv : Invar μ E) (hegm : EGM) {δ : ℝ} (hd : 1/3 < δ)
    (hm : ∀ n, 0 < n → μ.real (E n) = δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ K : ℕ, 0 < K ∧ ∀ n b : ℕ, 0 < n → 0 < b →
      μ.real (window E n K) + γ ≤ 3 * μ.real (E b ∩ window E n K) := by
  let α := (δ+1/3)/2
  let γ := δ-α
  have ha : 1/3 < α := by unfold α; linarith
  have hg : 0 < γ := by unfold γ α; linarith
  have hmU : MeasurableSet (event E) := MeasurableSet.iUnion (window_meas hE one_pos)
  have hmo : Monotone (window E 1) := by
    intro k l hkl ω hw
    obtain ⟨i,j,hi,hj,h,a⟩ := mem_window.mp hw
    exact mem_window.mpr ⟨i,j,hi,hj,h.trans hkl,a⟩
  have tend : Tendsto (fun k => μ.real (window E 1 k)) atTop (𝓝 (μ.real (event E))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ (event E))).comp
      (tendsto_measure_iUnion_atTop hmo)
  obtain ⟨K,hK,hnear⟩ := ((eventually_gt_atTop (0:ℕ)).and (tend.eventually
    (lt_mem_nhds (show μ.real (event E) - γ/3 < μ.real (event E) by linarith)))).exists
  change μ.real (event E) - γ/3 < μ.real (window E 1 K) at hnear
  refine ⟨γ,hg,K,hK,?_⟩
  intro n b hn hb
  obtain ⟨T,hT,ht⟩ := hinv n hn
  have eq := hT.measureReal_preimage (window_meas hE one_pos K).nullMeasurableSet
  rw [win_pre ht] at eq
  have diff : μ.real (E b \ window E n K) ≤
      μ.real (E b \ event E) + μ.real (event E \ window E n K) := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro ω hw
    by_cases he : ω ∈ event E
    · exact Or.inr ⟨he,hw.2⟩
    · exact Or.inl ⟨hw.1,he⟩
  rw [measureReal_sdiff (window_sub E hn K) (window_meas hE hn K)] at diff
  have hout := outside_bound hE hinv hegm ha hb
  have sum : μ.real (E b ∩ window E n K) + μ.real (E b \ window E n K) = δ :=
    (measureReal_inter_add_sdiff (window_meas hE hn K)).trans (hm b hb)
  have aux := mul_nonneg (show 0 ≤ 3 * α - 1 by linarith) (measureReal_nonneg (μ := μ) (s := event E))
  have ag : γ = δ - α := rfl
  linarith

/-- Extend a sum under an injective change of index. -/
lemma sum_inject {s t : Finset ℕ} {f g : ℕ → ℝ} (j : ℕ → ℕ)
    (hsub : ∀ b ∈ s, j b ∈ t)
    (hj : Set.InjOn j s) (heq : ∀ b ∈ s, f b = g (j b))
    (hp : ∀ b, 0 ≤ g b) : ∑ b ∈ s, f b ≤ ∑ b ∈ t, g b := by
  have ht : s.image j ⊆ t := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    exact hsub b hb
  calc
    _ = ∑ b ∈ s, g (j b) := sum_congr rfl heq
    _ = ∑ b ∈ s.image j, g b := (sum_image hj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ht (fun b _ _ => hp b)

def tri (E : ℕ → Set Ω) (a b : ℕ) : Set Ω := (E a ∩ E b) ∩ E (a+b)

omit [MeasurableSpace Ω] in
lemma triple_bit (E : ℕ → Set Ω) (ω : Ω) (b x y : ℕ)
    (h1 : ω ∈ E x) (h2 : ω ∈ E y) (h3 : ω ∈ E (x+y)) :
    bit (E b) ω + bit (E (b+x)) ω + bit (E (b+(x+y))) ω ≤
    1 + bit (tri E x b) ω + bit (tri E y (b+x)) ω + bit (tri E (x+y) b) ω := by
  have eq : y+(b+x) = b+(x+y) := by omega
  unfold bit tri
  simp only [Set.mem_inter_iff, Nat.add_comm x b, Nat.add_comm (x+y) b, eq,
    h1, h2, h3, true_and]
  by_cases h : ω ∈ E b <;> by_cases h' : ω ∈ E (b+x) <;>
    by_cases h'' : ω ∈ E (b+(x+y)) <;> norm_num [h,h',h'']

omit [MeasurableSpace Ω] in
/-- The deterministic three-translate estimate, before taking expectations.
The middle interval has two margins of width h. -/
lemma three_translates (E : ℕ → Set Ω) (ω : Ω)
    (n h N K : ℕ) (hb : n*K ≤ h) (hN : 4*h ≤ N) :
    3 * ∑ b ∈ Ioc (2*h) (N-2*h), bit (E b ∩ window E n K) ω ≤
    ((N:ℝ)-3*h) * bit (window E n K) ω +
      3 * ∑ j ∈ Icc 1 K, ∑ b ∈ Ioc h (N-h), bit (tri E (n*j) b) ω := by
  let U := Ioc (2*h) (N-2*h)
  let V := Ioc h (N-2*h)
  let R := ∑ j ∈ Icc 1 K, ∑ b ∈ Ioc h (N-h), bit (tri E (n*j) b) ω
  have rpos : 0 ≤ R := sum_nonneg fun _ _ => sum_nonneg fun _ _ => bit_nonneg _ _
  by_cases hw : ω ∈ window E n K
  case neg =>
    have zero : ∀ b, bit (E b ∩ window E n K) ω = 0 := fun b => by simp [bit,hw]
    rw [show bit (window E n K) ω = 0 from ite_eq_right hw]
    simp only [zero, sum_const_zero, mul_zero, zero_add]
    exact mul_nonneg (by norm_num) rpos
  rw [show bit (window E n K) ω = 1 from ite_eq_left hw, mul_one]
  have reduce : ∀ b, bit (E b ∩ window E n K) ω = bit (E b) ω := fun b => by simp [bit,hw]
  simp only [reduce]
  have lo (d : ℕ) (hd : d ≤ h) :
      (∑ b ∈ U, bit (E b) ω) ≤ ∑ b ∈ V, bit (E (b+d)) ω := by
    refine sum_inject (fun b => b-d) ?_ ?_ ?_ (fun _ => bit_nonneg _ _)
    · intro b hmem
      obtain ⟨hl,hr⟩ := mem_Ioc.mp hmem
      exact mem_Ioc.mpr ⟨by omega,by omega⟩
    · intro b hb c hc hbc
      have hbc1 := mem_Ioc.mp (show b ∈ U from hb)
      have hbc2 := mem_Ioc.mp (show c ∈ U from hc)
      dsimp at hbc
      omega
    · intro b hmem
      have := mem_Ioc.mp hmem
      rw [Nat.sub_add_cancel (by omega : d ≤ b)]
  have hi (j d : ℕ) (hj : j ∈ Icc 1 K) (hd : d ≤ h) :
      (∑ b ∈ V, bit (tri E (n*j) (b+d)) ω) ≤ R := by
    calc
      _ ≤ ∑ b ∈ Ioc h (N-h), bit (tri E (n*j) b) ω := by
        refine sum_inject (fun b => b+d) ?_ ?_ (fun _ _ => rfl) (fun _ => bit_nonneg _ _)
        · intro b hmem
          have := mem_Ioc.mp hmem
          exact mem_Ioc.mpr ⟨by omega,by omega⟩
        · intro b _ c _ eq
          exact Nat.add_right_cancel eq
      _ ≤ R := single_le_sum (fun _ _ => sum_nonneg fun _ _ => bit_nonneg _ _) hj
  obtain ⟨i,j,hi1,hj1,hij,h1,h2,h3⟩ := mem_window.mp hw
  let x := n*i
  let y := n*j
  have hx : x ≤ h := (Nat.mul_le_mul_left n (show i ≤ K by omega)).trans hb
  have hxy : x+y ≤ h := by
    dsimp [x,y]
    rw [← mul_add]
    exact (Nat.mul_le_mul_left n hij).trans hb
  have h3' : ω ∈ E (x+y) := by simpa [x,y,mul_add] using h3
  have hsum := sum_le_sum (s:=V) (fun b _ => triple_bit E ω b x y h1 h2 h3')
  have l0 := lo 0 (Nat.zero_le h)
  have lx := lo x hx
  have lxy := lo (x+y) hxy
  have hi0 := hi i 0 (mem_Icc.mpr ⟨hi1,by omega⟩) (Nat.zero_le h)
  have hjx := hi j x (mem_Icc.mpr ⟨hj1,by omega⟩) hx
  have hij0 := hi (i+j) 0 (mem_Icc.mpr ⟨by omega,hij⟩) (Nat.zero_le h)
  have hc : (V.card : ℝ) = (N:ℝ)-3*h := by
    unfold V
    rw [Nat.card_Ioc, Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast
    ring
  simp only [Nat.add_zero, mul_add, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
    hc] at hsum l0 hi0 hij0
  change 3 * (∑ b ∈ U, bit (E b) ω) ≤ ((N:ℝ)-3*h) + 3 * R
  dsimp [x,y] at hsum lx lxy hjx
  linarith only [hsum,l0,lx,lxy,hi0,hjx,hij0]

/-- Averaging the three translates over the probability space. -/
lemma row_bound {E : ℕ → Set Ω} (hE : ∀ n, 0 < n → MeasurableSet (E n))
    (p : ℕ → ℕ → ℝ) (hp : ∀ a b, 0 < a → 0 < b → p a b = μ.real ((E a ∩ E b) ∩ E (a+b)))
    {γ : ℝ} {K : ℕ} (hw : ∀ n b : ℕ, 0 < n → 0 < b →
      μ.real (window E n K) + γ ≤ 3 * μ.real (E b ∩ window E n K))
    (n h N : ℕ) (hn : 0 < n) (hb : n*K ≤ h) (hN : 4*h ≤ N) :
    γ*((N:ℝ)-4*h) - h ≤ 3*∑ j ∈ Icc 1 K, ∑ b ∈ Ioc h (N-h), p (n*j) b := by
  let V := window E n K
  let U := Ioc (2*h) (N-2*h)
  let B := Ioc h (N-h)
  have hv : MeasurableSet V := window_meas hE hn K
  have hl : ∀ b ∈ U, MeasurableSet (E b ∩ V) := by
    intro b hbm
    have := mem_Ioc.mp hbm
    exact (hE b (by omega)).inter hv
  have hr : ∀ j ∈ Icc 1 K, ∀ b ∈ B, MeasurableSet (tri E (n*j) b) := by
    intro j hj b hbm
    have hj' : 0 < j := (mem_Icc.mp hj).1
    have hb' : 0 < b := (Nat.zero_le h).trans_lt (mem_Ioc.mp hbm).1
    exact ((hE _ (by positivity)).inter (hE _ hb')).inter (hE _ (by positivity))
  have hleft := integrable_finsetSum (μ:=μ) U (fun b hmem => int_bit (hl b hmem))
  have hright := integrable_finsetSum (μ:=μ) (Icc 1 K) (fun j hj =>
    integrable_finsetSum B (fun b hmem => int_bit (hr j hj b hmem)))
  have hav := integral_mono (μ:=μ) (hleft.const_mul 3)
    (((int_bit hv).const_mul ((N:ℝ)-3*h)).add (hright.const_mul 3))
    (fun ω => three_translates E ω n h N K hb hN)
  simp only [Pi.add_apply] at hav
  rw [integral_const_mul, integral_finsetSum U (fun b hmem => int_bit (hl b hmem)),
    integral_add ((int_bit hv).const_mul ((N:ℝ)-3*h)) (hright.const_mul 3),
    integral_const_mul, avg_bit hv, integral_const_mul, integral_finsetSum (Icc 1 K)
      (fun j hj => integrable_finsetSum B (fun b hmem => int_bit (hr j hj b hmem)))] at hav
  have low : ((N:ℝ)-4*h)*(μ.real V+γ) ≤ 3*∑ b ∈ U, ∫ ω, bit (E b ∩ V) ω ∂μ := by
    have hc : (U.card:ℝ) = (N:ℝ)-4*h := by
      unfold U
      rw [Nat.card_Ioc,Nat.sub_sub,Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [← hc, ← nsmul_eq_mul, ← sum_const, mul_sum]
    refine sum_le_sum fun b hmem => ?_
    rw [avg_bit (hl b hmem)]
    exact hw n b hn ((Nat.zero_le _).trans_lt (mem_Ioc.mp hmem).1)
  have right_eq : (∑ j ∈ Icc 1 K, ∫ ω, ∑ b ∈ B, bit (tri E (n*j) b) ω ∂μ) =
      ∑ j ∈ Icc 1 K, ∑ b ∈ B, p (n*j) b := by
    refine sum_congr rfl fun j hj => ?_
    rw [integral_finsetSum B (fun b hmem => int_bit (hr j hj b hmem))]
    refine sum_congr rfl fun b hmem => ?_
    exact (avg_bit (hr j hj b hmem)).trans (hp _ _
      (Nat.mul_pos hn (mem_Icc.mp hj).1) ((Nat.zero_le _).trans_lt (mem_Ioc.mp hmem).1)).symm
  rw [right_eq] at hav
  have hupper := mul_le_mul_of_nonneg_left (measureReal_le_one (μ:=μ) (s:=V))
    (Nat.cast_nonneg (α:=ℝ) h)
  linarith only [hav,low,hupper]

end Rect

/-- Keeping j fixed makes the map (n,b) ↦ (n*j,b) injective. -/
theorem rect_column (p : ℕ → ℕ → ℝ)
    (hpos : ∀ a b : ℕ, 0 < a → 0 < b → 0 ≤ p a b)
    (I K H N : ℕ) (hI : I*K ≤ H) (j : ℕ) (hj : j ∈ Icc 1 K) :
    ∑ n ∈ Icc 1 I, ∑ b ∈ Ioc (I*K) (N-I*K), p (n*j) b ≤
      ∑ z ∈ pairs H N, p z.1 z.2 := by
  let S := Icc 1 I ×ˢ Ioc (I*K) (N-I*K)
  let f : ℕ × ℕ → ℕ × ℕ := fun x => (x.1*j,x.2)
  obtain ⟨hj₀,hjK⟩ := mem_Icc.mp hj
  have hf : Set.InjOn f ↑S := by
    intro x _ y _ h
    have e := congrArg Prod.snd h
    have d := congrArg Prod.fst h
    exact Prod.ext (Nat.mul_right_cancel hj₀ d) e
  have hs : S.image f ⊆ pairs H N := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rcases mem_product.mp hx with ⟨hx₁,hx₂⟩
    rcases mem_Icc.mp hx₁ with ⟨h1,h2⟩
    rcases mem_Ioc.mp hx₂ with ⟨h3,h4⟩
    have h5 := Nat.mul_le_mul h2 hjK
    have h6 := Nat.mul_pos (show 0 < x.1 from h1) (show 0 < j from hj₀)
    simp only [pairs, f, mem_filter, mem_product, mem_Icc]
    omega
  calc
    _ = ∑ z ∈ S.image f, p z.1 z.2 := by
      rw [sum_image hf, sum_product]
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg hs ?_
      intro z hz _
      rcases mem_product.mp (mem_filter.mp hz).1 with ⟨ha,hb⟩
      exact hpos _ _ (mem_Icc.mp ha).1 (mem_Icc.mp hb).1

/-- A row estimate with only K dilates suffices for a uniform rectangular bound. -/
theorem rect_sum (p : ℕ → ℕ → ℝ)
    (hpos : ∀ a b : ℕ, 0 < a → 0 < b → 0 ≤ p a b) (γ : ℝ) (hγ : 0 < γ)
    (K : ℕ) (hK : 0 < K)
    (hrow : ∀ n h N : ℕ, 0 < n → n*K ≤ h → 4*h ≤ N →
      γ*((N:ℝ)-4*h) - h ≤ 3*∑ j ∈ Finset.Icc 1 K, ∑ b ∈ Finset.Ioc h (N-h), p (n*j) b) :
    ∃ c:ℝ, 0<c ∧ ∃ H₀:ℕ, ∀ H N : ℕ, H₀ ≤ H → H ≤ N →
      c*H*N ≤ ∑ z ∈ pairs H N, p z.1 z.2 := by
  obtain ⟨C,hC⟩ := exists_nat_gt (max (4*(K:ℝ)) (2*(4*γ+1)*K/γ))
  have hCK : 4*K < C := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hC)
  have hCγ := (div_lt_iff₀ hγ).mp (lt_of_le_of_lt (le_max_right _ _) hC)
  have hCp : 0 < C := by omega
  refine ⟨γ/(12*K*C),by positivity,2*C,?_⟩
  intro H N hH hN
  let I := H/C
  have hi : I*C ≤ H := by rw [mul_comm]; exact Nat.mul_div_le H C
  have hk : 4*(I*K) ≤ H := by
    rw [← mul_assoc, mul_comm 4 I, mul_assoc]
    exact (Nat.mul_le_mul_left I hCK.le).trans hi
  have hL : (H:ℝ) ≤ 2*I*C := by
    have hlt : H < I*C + C := Nat.lt_div_mul_add hCp
    have : H ≤ 2*I*C := by rw [mul_assoc]; omega
    exact_mod_cast this
  have hbound : γ*N/2 ≤ γ*((N:ℝ)-4*(↑(I*K):ℝ)) - ↑(I*K) := by
    push_cast
    have hIC : (I:ℝ)*C ≤ N := by exact_mod_cast (hi.trans hN)
    have e₁ := mul_le_mul_of_nonneg_left hIC hγ.le
    have e₂ := mul_le_mul_of_nonneg_left hCγ.le (Nat.cast_nonneg (α:=ℝ) I)
    linarith only [e₁,e₂]
  let S := ∑ z ∈ pairs H N, p z.1 z.2
  have hev : (I:ℝ)*(γ*N/2) ≤ 3*(K*S) := by
    calc
      _ = ∑ _i ∈ Icc 1 I, γ*N/2 := by simp [sum_const,Nat.card_Icc,nsmul_eq_mul]
      _ ≤ ∑ n ∈ Icc 1 I, 3*∑ j ∈ Icc 1 K, ∑ b ∈ Ioc (I*K) (N-I*K), p (n*j) b := by
        refine sum_le_sum (fun n hn => hbound.trans ?_)
        obtain ⟨hna,hnb⟩ := mem_Icc.mp hn
        exact hrow n (I*K) N hna (Nat.mul_le_mul_right _ hnb) (hk.trans hN)
      _ = 3*∑ j ∈ Icc 1 K, ∑ n ∈ Icc 1 I, ∑ b ∈ Ioc (I*K) (N-I*K), p (n*j) b := by
        rw [← mul_sum, sum_comm]
      _ ≤ 3*∑ _j ∈ Icc 1 K, S := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_sum (fun j hj => rect_column p hpos I K H N (by omega) j hj)
      _ = 3*(K*S) := by simp [sum_const,Nat.card_Icc,nsmul_eq_mul]
  change γ/(12*K*C)*H*N ≤ S
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have b₁ := mul_le_mul_of_nonneg_left hL (show (0:ℝ) ≤ γ*N by positivity)
  have b₂ := mul_le_mul_of_nonneg_left hev (Nat.cast_nonneg (α:=ℝ) C)
  linarith only [b₁,b₂]

/-- A positive lower bound for the unweighted rectangular average. The
constant and threshold can depend on the dilation-invariant law. -/
theorem rect_average {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℕ → Set Ω) (hE : ∀ n : ℕ, 0 < n → MeasurableSet (E n)) (δ : ℝ) (hδ : 1/3 < δ)
    (hm : ∀ n : ℕ, 0 < n → μ.real (E n) = δ) (p : ℕ → ℕ → ℝ)
    (hp : ∀ a b : ℕ, 0 < a → 0 < b → p a b = μ.real ((E a ∩ E b) ∩ E (a+b)))
    (hinv : Rect.Invar μ E) (hegm : EGM) :
    ∃ c : ℝ, 0 < c ∧ ∃ H₀ : ℕ, ∀ H N : ℕ, H₀ ≤ H → H ≤ N →
      c*H*N ≤ ∑ z ∈ pairs H N, p z.1 z.2 := by
  obtain ⟨γ,hγ,K,hK,hwindow⟩ := Rect.get_window hE hinv hegm hδ hm
  have hpos : ∀ a b : ℕ, 0 < a → 0 < b → 0 ≤ p a b := by
    intro a b ha hb
    rw [hp a b ha hb]
    exact measureReal_nonneg
  exact rect_sum p hpos γ hγ K hK (Rect.row_bound hE p hp hwindow)

open Rect

/-- The Schur-triple case of arithmetic removal, counting distinct summands once. -/
def Green : Prop := ∀ ε : ℝ, 0 < ε → ∃ β : ℝ, 0 < β ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
  ∀ S : Finset ℕ, S ⊆ Icc 1 N →
    (((pairs N N).filter (fun z => z.1 ∈ S ∧ z.2 ∈ S ∧ z.1+z.2 ∈ S)).card : ℝ) < β*N*N →
    ∃ A : Finset ℕ, A ⊆ S ∧ (∀ x ∈ A, ∀ y ∈ A, x+y ∉ A) ∧ ((S \ A).card : ℝ) ≤ ε*N

section
open SimpleGraph

namespace Removal

/-- The graph on [0,2N) whose edge lengths lie in S. -/
def graph (N : ℕ) (S : Finset ℕ) : SimpleGraph (Fin (2*N)) where
  Adj x y := x ≠ y ∧ Nat.dist x.val y.val ∈ S
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, by rw [Nat.dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {N : ℕ} {S : Finset ℕ}

def vertex (hN : 0 < N) (i : ℕ) : Fin (2*N) :=
  if h : i < 2*N then ⟨i,h⟩ else ⟨0,by omega⟩

lemma vertex_val (hN : 0 < N) {i : ℕ} (hi : i < 2*N) : (vertex hN i).val = i := by
  simp [vertex,hi]

lemma vertex_fin (hN : 0 < N) (i : Fin (2*N)) : vertex hN i.val = i :=
  Fin.ext (vertex_val hN i.isLt)

lemma ordered {G : SimpleGraph (Fin (2*N))} {t : Finset (Fin (2*N))} (ht : G.IsNClique 3 t) :
    ∃ x y z, x ≤ y ∧ y ≤ z ∧ G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {x,y,z} := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := is3Clique_iff.mp ht
  rcases le_total a b with h|h
  · rcases le_total b c with k|k
    · exact ⟨a,b,c,h,k,ab,ac,bc,rfl⟩
    rcases le_total a c with l|l
    · exact ⟨a,c,b,l,k,ac,ab,bc.symm,by rw [pair_comm b c]⟩
    · exact ⟨c,a,b,l,h,ac.symm,bc.symm,ab,by ext; simp; tauto⟩
  · rcases le_total a c with k|k
    · exact ⟨b,a,c,h,k,ab.symm,bc,ac,by rw [insert_comm a b]⟩
    rcases le_total b c with l|l
    · exact ⟨b,c,a,l,k,bc,ab.symm,ac.symm,by ext; simp; tauto⟩
    · exact ⟨c,b,a,l,h,bc.symm,ac.symm,ab.symm,by ext; simp; tauto⟩

def triples (N : ℕ) (S : Finset ℕ) :=
  (pairs N N).filter (fun z => z.1 ∈ S ∧ z.2 ∈ S ∧ z.1+z.2 ∈ S)

def gaps (N : ℕ) (S : Finset ℕ) :=
  (triples N S ∪ (triples N S).image Prod.swap) ∪ (Icc 1 N).image (fun i => (i,i))

lemma mem_gaps (hS : S ⊆ Icc 1 N) {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : a+b ∈ S) :
    (a,b) ∈ gaps N S := by
  have h := (mem_Icc.mp (hS hc)).2
  rcases lt_trichotomy a b with h'|rfl|h'
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hS ha,hS hb⟩,h',h⟩,ha,hb,hc⟩))
  · exact mem_union_right _ (mem_image.mpr ⟨a,hS ha,rfl⟩)
  · rw [add_comm] at hc h
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(b,a),mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hS hb,hS ha⟩,h',h⟩,hb,ha,hc⟩,rfl⟩))

lemma gaps_card (N : ℕ) (S : Finset ℕ) : (gaps N S).card ≤ 2*(triples N S).card + N := by
  refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans ?_) ?_)
  · rw [two_mul]
    exact Nat.add_le_add_left card_image_le _
  · exact card_image_le.trans (by simp [Nat.card_Icc])

lemma triangles (hN : 0 < N) (hS : S ⊆ Icc 1 N) :
    ((graph N S).cliqueFinset 3).card ≤ (2*N)*(2*(triples N S).card + N) := by
  let F : ℕ × ℕ × ℕ → Finset (Fin (2*N)) := fun t =>
    {vertex hN t.1, vertex hN (t.1+t.2.1), vertex hN (t.1+t.2.1+t.2.2)}
  have sub : (graph N S).cliqueFinset 3 ⊆ (range (2*N) ×ˢ gaps N S).image F := by
    intro t ht
    obtain ⟨x,y,z,hxy,hyz,h1,h3,h2,rfl⟩ := ordered (mem_cliqueFinset_iff.mp ht)
    have ha := h1.2
    have hb := h2.2
    have hc := h3.2
    change x.val ≤ y.val at hxy
    change y.val ≤ z.val at hyz
    rw [Nat.dist_eq_sub_of_le hxy] at ha
    rw [Nat.dist_eq_sub_of_le hyz] at hb
    rw [Nat.dist_eq_sub_of_le (hxy.trans hyz),
      show z.val-x.val = y.val-x.val+(z.val-y.val) by omega] at hc
    refine mem_image.mpr ⟨(x.val, y.val-x.val, z.val-y.val),
      mem_product.mpr ⟨mem_range.mpr x.isLt, mem_gaps hS ha hb hc⟩, ?_⟩
    simp only [F, Nat.add_sub_of_le hxy, Nat.add_sub_of_le hyz, vertex_fin]
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  rw [card_product, card_range]
  exact Nat.mul_le_mul_left _ (gaps_card N S)

def gap {m : ℕ} : Sym2 (Fin m) → ℕ :=
  Sym2.lift ⟨fun x y => Nat.dist x.val y.val, fun _ _ => Nat.dist_comm _ _⟩

def losses (X : Finset (Sym2 (Fin (2*N)))) (a : ℕ) :=
  (X.filter (fun e => gap e = a)).card

def gone (hN : 0 < N) (X : Finset (Sym2 (Fin (2*N)))) (s a : ℕ) :=
  (range N).filter (fun i => s(vertex hN (i+s), vertex hN (i+s+a)) ∈ X)

lemma gone_le (hN : 0 < N) (X : Finset (Sym2 (Fin (2*N)))) (s a : ℕ) (h : s+a ≤ N) :
    (gone hN X s a).card ≤ losses X a := by
  refine card_le_card_of_injOn (fun i => s(vertex hN (i+s), vertex hN (i+s+a))) ?_ ?_
  · intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    have hi' := mem_range.mp h1
    refine mem_filter.mpr ⟨h2,?_⟩
    change Nat.dist (vertex hN (i+s)).val (vertex hN (i+s+a)).val = a
    rw [vertex_val hN (by omega),vertex_val hN (by omega),
      Nat.dist_eq_sub_of_le (by omega)]
    omega
  · intro i hi j hj he
    have hi' := mem_range.mp (mem_filter.mp hi).1
    have hj' := mem_range.mp (mem_filter.mp hj).1
    rcases Sym2.eq_iff.mp he with ⟨e,f⟩ | ⟨e,f⟩ <;>
      have e' := congrArg Fin.val e <;> have f' := congrArg Fin.val f <;>
      rw [vertex_val hN (by omega),vertex_val hN (by omega)] at e' f' <;> omega

lemma adj (hN : 0 < N) {x d : ℕ} (hx : x+d < 2*N) (hd : 0 < d) (h : d ∈ S) :
    (graph N S).Adj (vertex hN x) (vertex hN (x+d)) := by
  constructor
  · intro e
    have e' := congrArg Fin.val e
    rw [vertex_val hN (by omega),vertex_val hN hx] at e'
    omega
  · rw [vertex_val hN (by omega),vertex_val hN hx,
      Nat.dist_eq_sub_of_le (by omega),Nat.add_sub_cancel_left]
    exact h

def good (S : Finset ℕ) (X : Finset (Sym2 (Fin (2*N)))) :=
  S.filter (fun a => 3*losses X a < N)

lemma good_free (hN : 0 < N) (hS : S ⊆ Icc 1 N)
    (G : SimpleGraph (Fin (2*N))) [DecidableRel G.Adj] (hg : G.CliqueFree 3) :
    let A := good S ((graph N S).edgeFinset \ G.edgeFinset)
    ∀ a ∈ A, ∀ b ∈ A, a+b ∉ A := by
  intro A a ha b hb hab
  let X := (graph N S).edgeFinset \ G.edgeFinset
  obtain ⟨ha',ea⟩ := mem_filter.mp ha
  obtain ⟨hb',eb⟩ := mem_filter.mp hb
  obtain ⟨hc',ec⟩ := mem_filter.mp hab
  have hpa : 0 < a := (mem_Icc.mp (hS ha')).1
  have hpb : 0 < b := (mem_Icc.mp (hS hb')).1
  have hc := (mem_Icc.mp (hS hc')).2
  have sub : range N ⊆ (gone hN X 0 a ∪ gone hN X a b) ∪ gone hN X 0 (a+b) := by
    intro i hi
    have hi' := mem_range.mp hi
    by_contra h
    simp only [gone,mem_union,mem_filter,hi,true_and,add_zero,← add_assoc,not_or] at h
    have keep {x y} (hx : (graph N S).Adj x y) (he : s(x,y) ∉ X) : G.Adj x y := by
      by_contra hxy
      exact he (mem_sdiff.mpr ⟨mem_edgeFinset.mpr ((graph N S).mem_edgeSet.mpr hx),
        fun h' => hxy (G.mem_edgeSet.mp (mem_edgeFinset.mp h'))⟩)
    have ax := adj hN (x := i) (by omega) hpa ha'
    have bx := adj hN (x := i+a) (by omega) hpb hb'
    have cx := adj hN (x := i) (by omega) (show 0 < a+b by omega) hc'
    rw [← add_assoc] at cx
    exact hg _ (is3Clique_triple_iff.mpr ⟨keep ax h.1.1,keep cx h.2,keep bx h.1.2⟩)
  have n := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
      (gone_le hN X 0 a (by omega)) (gone_le hN X a b hc)))
      (gone_le hN X 0 (a+b) (by omega))))
  rw [card_range] at n
  change 3*losses X a < N at ea
  change 3*losses X b < N at eb
  change 3*losses X (a+b) < N at ec
  omega

lemma good_card (S : Finset ℕ) (X : Finset (Sym2 (Fin (2*N)))) :
    (S \ good S X).card * N ≤ 3*X.card := by
  calc
    _ = ∑ _a ∈ S \ good S X, N := by simp
    _ ≤ ∑ a ∈ S \ good S X, 3*losses X a := by
      refine sum_le_sum fun a h => ?_
      obtain ⟨hs,hm⟩ := mem_sdiff.mp h
      exact le_of_not_gt (fun hlt => hm (mem_filter.mpr ⟨hs,hlt⟩))
    _ ≤ _ := by
      unfold losses
      rw [← mul_sum, sum_card_fiberwise_eq_card_filter]
      exact Nat.mul_le_mul_left _ (card_filter_le _ _)

end Removal
open Removal

/-- The arithmetic removal assertion follows from graph triangle removal.
We use 2N vertices to count at least N translates of every Schur triple. -/
theorem green : Green := by
  intro ε he
  let β := triangleRemovalBound (ε/12)
  have hb : 0 < β := triangleRemovalBound_pos (by positivity)
  obtain ⟨K,hK⟩ := exists_nat_gt (1/β)
  refine ⟨β,hb,K+1,?_⟩
  intro N hN S hS hT
  have hn : 0 < N := by omega
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hk : 1 < β*N := by
    rw [mul_comm]
    exact (div_lt_iff₀ hb).mp (hK.trans (by exact_mod_cast (show K < N by omega)))
  change ((triples N S).card:ℝ) < β*N*N at hT
  have n₂ : (N:ℝ) < β*N*N := by simpa using mul_lt_mul_of_pos_right hk hn'
  have n₃ : (2:ℝ)*(triples N S).card + N < 4*β*N*N := by linarith only [hT,n₂,hn']
  have htri : (((graph N S).cliqueFinset 3).card : ℝ) <
      triangleRemovalBound (ε/12) * (Fintype.card (Fin (2*N)) : ℝ)^3 := by
    rw [Fintype.card_fin]
    push_cast
    calc
      _ ≤ (2*N : ℝ)*(2*(triples N S).card + N) := by exact_mod_cast triangles hn hS
      _ < (2*N : ℝ)*(4*β*N*N) := mul_lt_mul_of_pos_left n₃ (by positivity)
      _ = β*(2*N)^3 := by ring
  obtain ⟨G,hg,inst,hedges,hfree⟩ := triangle_removal htri
  let X := (graph N S).edgeFinset \ G.edgeFinset
  refine ⟨good S X,filter_subset _ _,good_free hn hS G hfree,?_⟩
  have hsub : G.edgeFinset ⊆ (graph N S).edgeFinset := edgeFinset_mono hg
  have hloss : (X.card : ℝ) < ε/12*(2*N : ℝ)^2 := by
    unfold X
    rw [card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub)]
    rw [Fintype.card_fin] at hedges
    push_cast at hedges
    exact hedges
  have hcard : ((S \ good S X).card : ℝ)*N ≤ 3*X.card := by exact_mod_cast good_card S X
  apply le_of_mul_le_mul_right _ hn'
  linarith only [hloss,hcard]

end

namespace Square

/-- At most one dilation of a fixed positive integer can hit a given deleted element. -/
lemma hits (T : Finset ℕ) (I d : ℕ) (hd : 0 < d) :
    (∑ i ∈ Icc 1 I, if i*d ∈ T then (1:ℝ) else 0) ≤ T.card := by
  rw [sum_boole]
  exact_mod_cast card_le_card_of_injOn (fun i : ℕ => i*d)
    (fun _ hi => (mem_filter.mp hi).2)
    (fun _ _ _ _ h => Nat.mul_right_cancel hd h)

lemma sparse {α ε : ℝ} {I N : ℕ} {D S A : Finset ℕ}
    (hd : ∀ d ∈ D, 0 < d)
    (hfree : ∀ B : Finset ℕ, B ⊆ D → (∀ x ∈ B, ∀ y ∈ B, x+y ∉ B) →
      (B.card : ℝ) ≤ α*D.card)
    (ha : ∀ x ∈ A, ∀ y ∈ A, x+y ∉ A) (hdel : ((S \ A).card : ℝ) ≤ ε*N) :
    (∑ i ∈ Icc 1 I, ∑ d ∈ D, if i*d ∈ S then (1:ℝ) else 0) ≤
      I*(α*D.card) + D.card*(ε*N) := by
  calc
    _ ≤ ∑ i ∈ Icc 1 I, ∑ d ∈ D, ((if i*d ∈ A then (1:ℝ) else 0) +
        (if i*d ∈ S \ A then (1:ℝ) else 0)) := by
      refine sum_le_sum fun i _ => sum_le_sum fun d _ => ?_
      by_cases h : i*d ∈ A <;> by_cases h' : i*d ∈ S <;> simp [h,h']
    _ ≤ _ := by
      simp only [sum_add_distrib]
      apply add_le_add
      · calc
          _ ≤ ∑ _i ∈ Icc 1 I, α*D.card := by
            refine sum_le_sum fun i _ => ?_
            rw [sum_boole]
            refine hfree _ (filter_subset _ _) ?_
            intro x hx y hy hxy
            have h := (mem_filter.mp hxy).2
            rw [mul_add] at h
            exact ha _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 h
          _ = _ := by simp [sum_const, Nat.card_Icc, nsmul_eq_mul]
      · rw [sum_comm]
        calc
          _ ≤ ∑ _d ∈ D, ε*N := sum_le_sum fun d h => (hits _ _ _ (hd d h)).trans hdel
          _ = _ := by rw [sum_const, nsmul_eq_mul]

variable {Ω : Type*}

lemma point (E : ℕ → Set Ω) (ω : Ω) {α ε β : ℝ} (ha : 0 < α) (he : 0 < ε) (hb : 0 < β)
    {I N : ℕ} (hi : I ≤ N) {D : Finset ℕ} (hd : ∀ d ∈ D, 0 < d)
    (hsize : ∀ d ∈ D, I*d ≤ N)
    (hfree : ∀ B : Finset ℕ, B ⊆ D → (∀ x ∈ B, ∀ y ∈ B, x+y ∉ B) →
      (B.card : ℝ) ≤ α*D.card)
    (hr : ∀ S : Finset ℕ, S ⊆ Icc 1 N →
      (((pairs N N).filter (fun z => z.1 ∈ S ∧ z.2 ∈ S ∧ z.1+z.2 ∈ S)).card : ℝ) < β*N*N →
      ∃ A : Finset ℕ, A ⊆ S ∧ (∀ x ∈ A, ∀ y ∈ A, x+y ∉ A) ∧ ((S \ A).card : ℝ) ≤ ε*N) :
    (β*N) * (∑ z ∈ Icc 1 I ×ˢ D, bit (E (z.1*z.2)) ω) ≤
      (β*N)*(I*(α*D.card) + D.card*(ε*N)) +
      D.card * (∑ z ∈ pairs N N, bit ((E z.1 ∩ E z.2) ∩ E (z.1+z.2)) ω) := by
  let S := (Icc 1 N).filter (fun i => ω ∈ E i)
  let T := (pairs N N).filter (fun z => z.1 ∈ S ∧ z.2 ∈ S ∧ z.1+z.2 ∈ S)
  have hT : (∑ z ∈ pairs N N, bit ((E z.1 ∩ E z.2) ∩ E (z.1+z.2)) ω) = (T.card : ℝ) := by
    refine Eq.trans ?_ (sum_boole (R:=ℝ)
      (fun z : ℕ × ℕ => z.1 ∈ S ∧ z.2 ∈ S ∧ z.1+z.2 ∈ S) (pairs N N))
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨hp,_,hs⟩ := mem_filter.mp hz
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    have h3 : z.1+z.2 ∈ Icc 1 N := mem_Icc.mpr ⟨le_add_right (mem_Icc.mp h1).1,hs⟩
    simp [S, bit, h1, h2, h3, and_assoc]
  rw [hT]
  by_cases ht : (T.card : ℝ) < β*N*N
  · obtain ⟨A,_,hs,hdel⟩ := hr S (filter_subset _ _) ht
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [sum_product]
    refine le_trans ?_ (sparse (I:=I) hd hfree hs hdel)
    refine sum_le_sum fun i hi' => sum_le_sum fun d hd' => ?_
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi'
    have hmem : i*d ∈ Icc 1 N := mem_Icc.mpr
      ⟨Nat.mul_pos h1 (hd d hd'), (Nat.mul_le_mul_right _ h2).trans (hsize d hd')⟩
    simp [bit,S,hmem]
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    calc
      _ ≤ (β*N) * ∑ _z ∈ Icc 1 I ×ˢ D, (1:ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine sum_le_sum fun z _ => ?_
        unfold bit
        split <;> norm_num
      _ = D.card*(β*N*I) := by simp [Nat.card_Icc]; ring
      _ ≤ D.card*(β*N*N) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_gt ht) (by positivity)

end Square

/-- Uniform in the probability space and in the family of events. For this
estimate only their common marginal is needed. -/
theorem square_uniform (hegm : EGM) {δ : ℝ} (hd : 1/3 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (E : ℕ → Set Ω), (∀ k, 0 < k → MeasurableSet (E k)) →
        (∀ k, 0 < k → μ.real (E k) = δ) →
        c*N*N ≤ ∑ z ∈ pairs N N, μ.real ((E z.1 ∩ E z.2) ∩ E (z.1+z.2)) := by
  let α := (δ+1/3)/2
  have ha : 1/3 < α := by unfold α; linarith
  have ha' : 0 < α := by linarith
  have hgap : 0 < δ-α := by unfold α; linarith
  obtain ⟨D,hD,hp,hfree⟩ := hegm α ha
  let K := D.max' hD
  have hK : 0 < K := hp K (D.max'_mem hD)
  let ε := (δ-α)/(4*K)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨β,hb,N₀,hr⟩ := green ε he
  refine ⟨β*ε,by positivity,max N₀ (2*K),?_⟩
  intro N hN Ω _ μ _ E hE hm
  obtain ⟨hN₀,hNK⟩ := max_le_iff.mp hN
  let I := N/K
  have hi : I ≤ N := Nat.div_le_self _ _
  have hsize : ∀ d ∈ D, I*d ≤ N := by
    intro d h
    exact (Nat.mul_le_mul_left I (D.le_max' d h)).trans
      (by rw [mul_comm]; exact Nat.mul_div_le _ _)
  have hgap' : α*I + 2*ε*N ≤ δ*I := by
    have hL : (N:ℝ) ≤ 2*I*K := by
      have hlt : N < I*K + K := Nat.lt_div_mul_add hK
      have : N ≤ 2*I*K := by rw [mul_assoc]; omega
      exact_mod_cast this
    have eq : 4*ε*K = δ-α := by unfold ε; field_simp
    have e₁ := mul_le_mul_of_nonneg_left hL he.le
    have e₂ := congrArg (fun x : ℝ => x*I) eq
    linarith only [e₁,e₂]
  have hm₁ : ∀ z ∈ Icc 1 I ×ˢ D, 0 < z.1*z.2 := by
    intro z hz
    obtain ⟨h1,h2⟩ := mem_product.mp hz
    exact Nat.mul_pos (mem_Icc.mp h1).1 (hp _ h2)
  have hm₂ : ∀ z ∈ pairs N N, MeasurableSet ((E z.1 ∩ E z.2) ∩ E (z.1+z.2)) := by
    intro z hz
    obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hz).1
    have h1' : 0 < z.1 := (mem_Icc.mp h1).1
    have h2' : 0 < z.2 := (mem_Icc.mp h2).1
    exact ((hE _ h1').inter (hE _ h2')).inter (hE _ (by positivity))
  let L := (β*N)*(I*(α*D.card) + D.card*(ε*N))
  have int₁ := fun z hz => int_bit (μ:=μ) (hE _ (hm₁ z hz))
  have int₂ := fun z hz => int_bit (μ:=μ) (hm₂ z hz)
  have av := integral_mono (μ:=μ)
    ((integrable_finsetSum _ int₁).const_mul (β*N))
    ((integrable_const L).add ((integrable_finsetSum _ int₂).const_mul (D.card:ℝ)))
    (fun ω => Square.point E ω ha' he hb hi hp hsize hfree (hr N hN₀))
  simp only [Pi.add_apply] at av
  rw [integral_const_mul, integral_finsetSum _ int₁,
    integral_add (integrable_const L) ((integrable_finsetSum _ int₂).const_mul (D.card:ℝ)),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_finsetSum _ int₂] at av
  have e₁ : (∑ z ∈ Icc 1 I ×ˢ D, ∫ ω, bit (E (z.1*z.2)) ω ∂μ) = (I:ℝ)*D.card*δ := by
    calc
      _ = ∑ _z ∈ Icc 1 I ×ˢ D, δ := sum_congr rfl fun z hz =>
        (avg_bit (hE _ (hm₁ z hz))).trans (hm _ (hm₁ z hz))
      _ = _ := by simp [sum_const, nsmul_eq_mul, Nat.card_Icc]
  have e₂ : (∑ z ∈ pairs N N, ∫ ω, bit ((E z.1 ∩ E z.2) ∩ E (z.1+z.2)) ω ∂μ) =
      ∑ z ∈ pairs N N, μ.real ((E z.1 ∩ E z.2) ∩ E (z.1+z.2)) :=
    sum_congr rfl fun z hz => avg_bit (hm₂ z hz)
  rw [e₁,e₂] at av
  have hcd : (0:ℝ) < D.card := by exact_mod_cast card_pos.mpr hD
  apply le_of_mul_le_mul_left _ hcd
  have hm' := mul_le_mul_of_nonneg_left hgap' (show 0 ≤ β*N*D.card by positivity)
  unfold L at av
  linarith only [av,hm']

end
end BLMS



/-!
# The finite Szemerédi theorem

Adapted from the earlier WeightedSumsets_Complete.lean. The density
Hales–Jewett argument follows Dodos, Kanellopoulos and Tyros,
*A simple proof of the density Hales–Jewett theorem* (arXiv:1209.4986).
-/

namespace Weighted

/-- The one-dimensional finite Szemerédi theorem at reciprocal integral densities. -/
def Szemeredi : Prop :=
  ∀ L H : ℕ, 0 < L → 0 < H → ∃ b : ℕ, 0 < b ∧
    ∀ A : Finset (Fin b), b ≤ H * A.card →
      ∃ x : Fin b, ∃ d : Fin (b+1), 0 < d.val ∧
        ∀ j : ℕ, j < L → ∃ t ∈ A, t.val = x.val + j * d.val

end Weighted

/-! ## Density Hales–Jewett -/

namespace Weighted

/-- Finite density Hales–Jewett theorem, with arbitrary positive real density. -/
def DHJ : Prop := ∀ k : ℕ, 0 < k → ∀ δ : ℝ, 0 < δ → ∃ n : ℕ,
  ∀ A : Finset (Fin n → Fin k), δ * (Fintype.card (Fin n → Fin k) : ℝ) ≤ (A.card : ℝ) →
    ∃ v : Fin n → Option (Fin k), (∃ i, v i = none) ∧ ∀ a, (fun i => (v i).getD a) ∈ A

end Weighted

/-! ## Finite words and subspaces -/

namespace Weighted.HJ
noncomputable section
open scoped Classical
abbrev W (α : Type) (n : ℕ) := Fin n → α

def IsSpace {α : Type} {m n : ℕ} (S : W α m → W α n) : Prop :=
  (∀ i, (∃ a, ∀ x, S x i = a) ∨ ∃ j, ∀ x, S x i = x j) ∧ ∀ j, ∃ i, ∀ x, S x i = x j

def av {X : Type} [Fintype X] (f : X → ℝ) : ℝ := (∑ x, f x) / (Fintype.card X : ℝ)

def ind (p : Prop) : ℝ := if p then 1 else 0

def den {X : Type} [Fintype X] (A : X → Prop) : ℝ := av (fun x => ind (A x))

def IsLine {α : Type} {n : ℕ} (L : α → W α n) : Prop :=
  (∀ i, (∃ a, ∀ x, L x i = a) ∨ ∀ x, L x i = x) ∧ ∃ i, ∀ x, L x i = x

def HasLine {α : Type} {n : ℕ} (A : W α n → Prop) : Prop :=
  ∃ L, IsLine L ∧ ∀ a, A (L a)

def DenseHJ (α : Type) [Fintype α] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ A : W α n → Prop, ε ≤ den A → HasLine A

def dropNew {α : Type} {n : ℕ} (a : α) (x : W (Option α) n) : W α n := fun i => (x i).getD a

def Insens {α : Type} {n : ℕ} (a : α) (A : W (Option α) n → Prop) : Prop :=
  ∀ x y, dropNew a x = dropNew a y → (A x ↔ A y)

def Tiles (α : Type) [Fintype α] : Prop :=
  ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∃ n : ℕ, ∀ (a : α) (D : W (Option α) n → Prop),
    Insens a D → ε ≤ den D → ∃ S : W (Option α) m → W (Option α) n, IsSpace S ∧ ∀ x, D (S x)

end
end Weighted.HJ

/-! ## Av -/

namespace Weighted.HJ
noncomputable section
open scoped Classical
variable {X Y α : Type} [Fintype X] [Fintype Y] {m n r : ℕ}

theorem av_const [Nonempty X] (a : ℝ) : av (fun _ : X => a) = a := by
  have hn : (Fintype.card X : ℝ) ≠ 0 := by positivity
  simp [av, mul_div_cancel_left₀, hn]

theorem av_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : av f ≤ av g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

theorem av_add (f g : X → ℝ) : av (fun x => f x + g x) = av f + av g := by
  simp [av, Finset.sum_add_distrib, add_div]

theorem av_sub (f g : X → ℝ) : av (fun x => f x - g x) = av f - av g := by
  simp [av, Finset.sum_sub_distrib, sub_div]

theorem av_mul (a : ℝ) (f : X → ℝ) : av (fun x => a * f x) = a * av f := by
  simp [av, ← Finset.mul_sum, mul_div_assoc]

theorem av_comm (f : X → Y → ℝ) :
    av (fun x => av (f x)) = av (fun y => av (fun x => f x y)) := by
  simp only [av, ← Finset.sum_div]
  rw [Finset.sum_comm, div_right_comm]

theorem av_append [Fintype α] (f : W α (m+n) → ℝ) :
    av f = av (fun x : W α m => av (fun y : W α n => f (Fin.append x y))) := by
  unfold av
  rw [← Equiv.sum_comp (Fin.appendEquiv m n) f,
      ← Fintype.card_congr (Fin.appendEquiv (α := α) m n), Fintype.card_prod,
      Fintype.sum_prod_type, Nat.cast_mul, ← Finset.sum_div, div_div, mul_comm]
  rfl

theorem den_append [Fintype α] (A : W α (m+n) → Prop) :
    den A = av (fun x : W α m => den (fun y : W α n => A (Fin.append x y))) :=
  av_append _

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> norm_num
theorem den_nonneg (A : X → Prop) : 0 ≤ den A :=
  div_nonneg (Finset.sum_nonneg fun x _ => ind_nonneg (A x)) (by positivity)
theorem den_le_one [Nonempty X] (A : X → Prop) : den A ≤ 1 :=
  (av_mono fun x => ind_le_one (A x)).trans_eq (av_const _)

theorem IsSpace.comp {S : W α m → W α n} {T : W α r → W α m}
    (hs : IsSpace S) (ht : IsSpace T) : IsSpace (fun x => S (T x)) := by
  constructor
  · intro i
    rcases hs.1 i with ⟨a,ha⟩ | ⟨j,hj⟩
    · exact Or.inl ⟨a, fun x => ha _⟩
    · rcases ht.1 j with ⟨a,ha⟩ | ⟨k,hk⟩
      · exact Or.inl ⟨a, fun x => (hj _).trans (ha x)⟩
      · exact Or.inr ⟨k, fun x => (hj _).trans (hk x)⟩
  · intro k
    obtain ⟨j,hj⟩ := ht.2 k
    obtain ⟨i,hi⟩ := hs.2 j
    exact ⟨i, fun x => (hi _).trans (hj x)⟩

theorem IsSpace.injective {S : W α m → W α n} (hs : IsSpace S) : Function.Injective S := by
  intro x y h
  funext i
  obtain ⟨j,hj⟩ := hs.2 i
  rw [← hj x, h, hj y]

end
end Weighted.HJ

/-! ## Graham–Rothschild for lines -/

namespace Weighted.HJ
open Combinatorics

noncomputable section
open scoped Classical

variable {α I J : Type}

/-- A distinguished parameter and J more parameters. A missing symbol in
the distinguished parameter makes the colour independent of the other ones. -/
private structure Front (c : (I → Option α) → Bool)
    (F : Option α → (J → Option α) → I → Option α) : Prop where
  coord : ∀ i, (∃ a : α, ∀ z t, F z t i = some a) ∨ (∀ z t, F z t i = z) ∨
    ∃ j, ∀ z t, F z t i = t j
  head : ∃ i, ∀ z t, F z t i = z
  tail : ∀ j, ∃ i, ∀ z t, F z t i = t j
  missing : ∃ b, ∀ t, c (F none t) = b
  present : ∃ d : (J → Option α) → Bool, ∀ a t, c (F (some a) t) = d t

/- A point of the tail subspace may specify any prefix coordinate.
If the prefix contains none, these extra letters together with α cover
the full alphabet Option α. No fixed none is used in the final space. -/
private lemma front_exists (α J : Type) [Finite α] [Finite J] :
    ∃ I : Type, ∃ _ : Finite I, ∀ c : (I → Option α) → Bool,
      ∃ F : Option α → (J → Option α) → I → Option α, Front c F := by
  obtain ⟨P,hP,hline⟩ := Line.exists_mono_in_high_dimension α ((J → Option α) → Bool)
  let _ : Fintype P := hP
  obtain ⟨T,hT,hspace⟩ := Subspace.exists_mono_in_high_dimension
    (α ⊕ P) ((P → Option α) → Bool) J
  let _ : Fintype T := hT
  refine ⟨P ⊕ T,inferInstance,?_⟩
  intro c
  let read (x : P → Option α) := Sum.elim some x
  let test (y : T → α ⊕ P) (x : P → Option α) := c (Sum.elim x (read x ∘ y))
  obtain ⟨B,b,hb⟩ := hspace test
  let glue (x : P → Option α) (t : J → Option α) :=
    Sum.elim x (fun i => Sum.elim (read x) t (B.idxFun i))
  obtain ⟨l,d,hd⟩ := hline (fun u t => c (glue (some ∘ u) t))
  let L := Line.map some l
  let F := fun z t => glue (L z) t
  have hp : ∀ i, (∃ a : α, ∀ z, L z i = some a) ∨ ∀ z, L z i = z := by
    intro i
    cases hi : l.idxFun i with
    | none => exact Or.inr (fun z => L.apply_none z i (by simp [L,Line.map,hi]))
    | some a => exact Or.inl ⟨a,fun z => Line.apply_some (by simp [L,Line.map,hi])⟩
  obtain ⟨u,hu⟩ := l.proper
  have hfront : ∀ z, L z u = z := fun z => L.apply_none z u (by simp [L,Line.map,hu])
  refine ⟨F,?_,⟨.inl u,fun z _ => hfront z⟩,?_,?_,?_⟩
  · rintro (i|i)
    · rcases hp i with ⟨a,ha⟩ | ha
      · exact Or.inl ⟨a,fun z _ => ha z⟩
      · exact Or.inr (Or.inl (fun z _ => ha z))
    · cases hi : B.idxFun i with
      | inr j => exact Or.inr (Or.inr ⟨j,by simp [F,glue,hi]⟩)
      | inl a =>
        cases a with
        | inl a => exact Or.inl ⟨a,by simp [F,glue,hi,read]⟩
        | inr p =>
          rcases hp p with ⟨a,ha⟩ | ha
          · exact Or.inl ⟨a,by simp only [F,glue,hi,read,Sum.elim_inr,Sum.elim_inl,ha]; simp⟩
          · exact Or.inr (Or.inl (by simp only [F,glue,hi,read,Sum.elim_inr,Sum.elim_inl,ha]; simp))
  · intro j
    obtain ⟨i,hi⟩ := B.proper j
    exact ⟨.inr i,by simp [F,glue,hi]⟩
  · refine ⟨b (L none),?_⟩
    intro t
    let y : J → α ⊕ P := fun j => match t j with
      | some a => .inl a
      | none => .inr u
    have hy : ∀ j, read (L none) (y j) = t j := by
      intro j
      unfold y
      cases t j with
      | none => exact hfront none
      | some a => rfl
    have he : F none t = Sum.elim (L none) (read (L none) ∘ B y) := by
      funext i
      cases i with
      | inl i => rfl
      | inr i =>
        cases hi : B.idxFun i with
        | inl a => simp [F,glue,hi,Subspace.apply_inl hi]
        | inr j => simp [F,glue,hi,Subspace.apply_inr hi,hy]
    rw [he]
    exact congrFun (hb y) (L none)
  · refine ⟨d,?_⟩
    intro a t
    unfold F L
    rw [Line.map_apply]
    exact congrFun (hd a) t

private def Holds (c : (I → Option α) → Bool) (b : Bool) (m : ℕ) :=
  ∃ S : W (Option α) m → I → Option α,
    (∀ i, (∃ a : α, ∀ x, S x i = some a) ∨ ∃ j, ∀ x, S x i = x j) ∧
    (∀ j, ∃ i, ∀ x, S x i = x j) ∧
    ∀ v, (∃ i, v i = none) → c (S v) = b

private lemma holds_zero [Nonempty α] (c : (I → Option α) → Bool) (b : Bool) :
    Holds c b 0 := by
  obtain ⟨a⟩ := (inferInstance : Nonempty α)
  exact ⟨fun _ _ => some a,fun _ => Or.inl ⟨a,fun _ => rfl⟩,fun j => j.elim0,
    fun _ ⟨i,_⟩ => i.elim0⟩

variable {c : (I → Option α) → Bool} {F : Option α → (J → Option α) → I → Option α}
    {d : (J → Option α) → Bool} {b : Bool} {m : ℕ}

private lemma Front.keep [Nonempty α] (hf : Front c F)
    (hd : ∀ a t, c (F (some a) t) = d t) (ht : Holds d b m) : Holds c b m := by
  obtain ⟨a⟩ := (inferInstance : Nonempty α)
  obtain ⟨S,hS,hs,hc⟩ := ht
  refine ⟨fun x => F (some a) (S x),?_,?_,fun v hv => (hd a _).trans (hc v hv)⟩
  · intro i
    rcases hf.coord i with ⟨u,he⟩|he|⟨j,he⟩
    · exact Or.inl ⟨u,fun _ => he _ _⟩
    · exact Or.inl ⟨a,fun _ => he _ _⟩
    · rcases hS j with ⟨u,hu⟩|⟨k,hk⟩
      · exact Or.inl ⟨u,fun x => (he _ _).trans (hu x)⟩
      · exact Or.inr ⟨k,fun x => (he _ _).trans (hk x)⟩
  · intro k
    obtain ⟨j,hj⟩ := hs k
    obtain ⟨i,hi⟩ := hf.tail j
    exact ⟨i,fun x => (hi _ _).trans (hj x)⟩

private lemma Front.extend (hf : Front c F)
    (hd : ∀ a t, c (F (some a) t) = d t) (hb : ∀ t, c (F none t) = b)
    (ht : Holds d b m) : Holds c b (m+1) := by
  obtain ⟨S,hS,hs,hc⟩ := ht
  let T (x : W (Option α) (m+1)) : W (Option α) m := fun j => x j.succ
  refine ⟨fun x => F (x 0) (S (T x)),?_,?_,?_⟩
  · intro i
    rcases hf.coord i with ⟨u,he⟩|he|⟨j,he⟩
    · exact Or.inl ⟨u,fun _ => he _ _⟩
    · exact Or.inr ⟨0,fun _ => he _ _⟩
    · rcases hS j with ⟨u,hu⟩|⟨k,hk⟩
      · exact Or.inl ⟨u,fun x => (he _ _).trans (hu (T x))⟩
      · exact Or.inr ⟨k.succ,fun x => (he _ _).trans (hk (T x))⟩
  · intro k
    cases k using Fin.cases with
    | zero =>
      obtain ⟨i,hi⟩ := hf.head
      exact ⟨i,fun x => hi _ _⟩
    | succ k =>
      obtain ⟨j,hj⟩ := hs k
      obtain ⟨i,hi⟩ := hf.tail j
      exact ⟨i,fun x => (hi _ _).trans (hj (T x))⟩
  · rintro v ⟨i,hi⟩
    change c (F (v 0) (S (T v))) = b
    cases he : v 0 with
    | none => exact hb _
    | some a =>
      rw [hd]
      apply hc
      cases i using Fin.cases with
      | zero => simp [he] at hi
      | succ i => exact ⟨i,hi⟩

/-- One new distinguished parameter increases one of the two colour dimensions.
The other colour keeps its previously attained dimensions. -/
private theorem dimension_sum (α : Type) [Finite α] [Nonempty α] (n : ℕ) :
    ∃ I : Type, ∃ _ : Finite I, ∀ c : (I → Option α) → Bool,
      ∃ r s : ℕ, r+s=n ∧ (∀ k ≤ r, Holds c false k) ∧ (∀ k ≤ s, Holds c true k) := by
  induction n with
  | zero =>
    refine ⟨Empty,inferInstance,fun c => ⟨0,0,rfl,?_,?_⟩⟩ <;>
      intro k hk <;> obtain rfl := Nat.eq_zero_of_le_zero hk <;> exact holds_zero c _
  | succ n ih =>
    obtain ⟨J,hJ,hj⟩ := ih
    obtain ⟨I,hI,hf⟩ := front_exists α J
    refine ⟨I,hI,?_⟩
    intro c
    obtain ⟨F,h⟩ := hf c
    obtain ⟨d,hd⟩ := h.present
    obtain ⟨r,s,hrs,hr,hs⟩ := hj d
    obtain ⟨b,hb⟩ := h.missing
    cases b with
    | false =>
      refine ⟨r+1,s,by omega,?_,fun k hk => h.keep hd (hs k hk)⟩
      rintro (_|k) hk
      · exact holds_zero c _
      · exact h.extend hd hb (hr k (by omega))
    | true =>
      refine ⟨r,s+1,by omega,fun k hk => h.keep hd (hr k hk),?_⟩
      rintro (_|k) hk
      · exact holds_zero c _
      · exact h.extend hd hb (hs k (by omega))

/-- Graham–Rothschild for two-coloured lines in a finite alphabet. A line is
encoded by the nonempty set of positions carrying the variable symbol none.
Constants of the resulting subspace all belong to the original alphabet. -/
theorem gr (α : Type) [Fintype α] [Nonempty α] (m : ℕ) :
    ∃ n : ℕ, ∀ c : W (Option α) n → Bool,
      ∃ S : W (Option α) m → W (Option α) n, IsSpace S ∧
        (∀ i, ∃ x, S x i ≠ none) ∧ ∃ b, ∀ v, (∃ i, v i = none) → c (S v) = b := by
  obtain ⟨I,hI,hi⟩ := dimension_sum α (2*m)
  let _ : Fintype I := Fintype.ofFinite I
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I,?_⟩
  intro c
  let d := fun x : I → Option α => c (x ∘ e.symm)
  obtain ⟨r,s,hrs,hr,hs⟩ := hi d
  obtain ⟨b,S,hS,hj,hb⟩ : ∃ b, Holds d b m := by
    by_cases h : m ≤ r
    · exact ⟨false,hr m h⟩
    · exact ⟨true,hs m (by omega)⟩
  refine ⟨fun x => S x ∘ e.symm,⟨?_,?_⟩,?_,b,hb⟩
  · intro i
    rcases hS (e.symm i) with ⟨a,ha⟩|hx
    · exact Or.inl ⟨some a,ha⟩
    · exact Or.inr hx
  · intro j
    obtain ⟨i,hi⟩ := hj j
    exact ⟨e i,by simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hi⟩
  · intro i
    obtain ⟨a⟩ := (inferInstance : Nonempty α)
    refine ⟨fun _ => some a,?_⟩
    rcases hS (e.symm i) with ⟨u,hu⟩|⟨j,hx⟩
    · simp [hu]
    · simp [hx]

end
end Weighted.HJ

/-! ## Extremal density -/

namespace Weighted.HJ
open Finset
open scoped Classical
noncomputable section

private theorem tail_no_line {β : Type} {r t : ℕ} {A : W β (r+t) → Prop}
    (hA : ¬ HasLine A) (x : W β r) :
    ¬ HasLine (fun y : W β t => A (Fin.append x y)) := by
  rintro ⟨L, ⟨hL, j, hj⟩, hmem⟩
  apply hA
  refine ⟨fun a => Fin.append x (L a), ⟨?_, Fin.natAdd r j, ?_⟩, hmem⟩
  · intro i
    cases i using Fin.addCases with
    | left i => exact Or.inl ⟨x i, fun a => Fin.append_left x (L a) i⟩
    | right i =>
      simp only [Fin.append_right]
      exact hL i
  · intro a
    exact (Fin.append_right x (L a) j).trans (hj a)

private theorem lower_of_avg {Y : Type} [Fintype Y] [Nonempty Y] (g : Y → ℝ)
    (δ η : ℝ) (hi : ∀ y, g y ≤ δ + η) (hlo : δ - η ≤ av g) (x : Y) :
    δ - 2 * (Fintype.card Y : ℝ) * η ≤ g x := by
  have hn : 0 < (Fintype.card Y : ℝ) := by positivity
  have hh : δ + η - g x ≤ ∑ y, (δ + η - g y) :=
    single_le_sum (f := fun y => δ + η - g y)
      (fun y _ => sub_nonneg.mpr (hi y)) (mem_univ x)
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at hh
  unfold av at hlo
  have hu := hi x
  have ht := (le_div_iff₀ hn).mp hlo
  nlinarith

/-- The maximal density sustained by line-free sets in every dimension.
At suitable longer dimensions, all sections over a fixed prefix length
simultaneously have density as close to the supremum as desired. -/
theorem extremal {β : Type} [Fintype β] [Nonempty β] (h : ¬ DenseHJ β) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      (∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ A : W β n → Prop, ¬ HasLine A → den A ≤ δ + ε) ∧
      (∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ t : ℕ, ∃ A : W β (r+t) → Prop,
        ¬ HasLine A ∧ ∀ x : W β r, δ - ε ≤ den (fun y : W β t => A (Fin.append x y))) := by
  let D : Set ℝ := {d | ∀ n : ℕ, ∃ A : W β n → Prop, ¬ HasLine A ∧ d ≤ den A}
  let δ := sSup D
  unfold DenseHJ at h
  push Not at h
  obtain ⟨d, hd, hbad⟩ := h
  have hdD : d ∈ D := by
    intro n
    obtain ⟨A, ha, hb⟩ := hbad n
    exact ⟨A, hb, ha⟩
  have hbound : ∀ b ∈ D, b ≤ 1 := by
    intro b hb
    obtain ⟨A, _, ha⟩ := hb 0
    exact ha.trans (den_le_one A)
  have hb : BddAbove D := ⟨1, hbound⟩
  have himax : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ A : W β n → Prop, ¬ HasLine A → den A ≤ δ + ε := by
    intro ε hε
    by_contra! hno
    have he : δ + ε ∈ D := by
      intro n
      obtain ⟨A, hn, hl⟩ := hno n
      exact ⟨A, hn, hl.le⟩
    exact not_lt.mpr (le_csSup hb he) (lt_add_of_pos_right δ hε)
  refine ⟨δ, hd.trans_le (le_csSup hb hdD), csSup_le ⟨d,hdD⟩ hbound, himax, ?_⟩
  intro r ε hε
  let η := ε / (2 * (Fintype.card (W β r) : ℝ))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨t, ht⟩ := himax η hη
  obtain ⟨z, hz, hclose⟩ := exists_lt_of_lt_csSup (s := D) ⟨d, hdD⟩ (sub_lt_self δ hη)
  obtain ⟨A, hA, ha⟩ := hz (r+t)
  let g (x : W β r) := den (fun y : W β t => A (Fin.append x y))
  have hi (x : W β r) : g x ≤ δ + η := ht _ (tail_no_line hA x)
  have hlo : δ - η ≤ av g := (hclose.le.trans ha).trans_eq (den_append A)
  refine ⟨t, A, hA, ?_⟩
  intro x
  have hh := lower_of_avg g δ η hi hlo x
  rw [show 2 * (Fintype.card (W β r) : ℝ) * η = ε from mul_div_cancel₀ _ (by positivity)] at hh
  exact hh

/-- Relabelling the alphabet preserves the density and the variable slots. -/
private theorem transport_dense {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)
    (hd : DenseHJ α) : DenseHJ β := by
  intro ε hε
  obtain ⟨n, hn⟩ := hd ε hε
  refine ⟨n, ?_⟩
  intro A hA
  let F : W α n ≃ W β n := Equiv.piCongrRight (fun _ => e)
  have he : den (fun w => A (F w)) = den A := by
    unfold den av
    rw [Fintype.card_congr F, F.sum_comp (fun w => ind (A w))]
  obtain ⟨L, ⟨hL, j, hj⟩, hmem⟩ := hn _ (hA.trans_eq he.symm)
  refine ⟨fun b => F (L (e.symm b)), ⟨?_, j, ?_⟩, fun b => hmem (e.symm b)⟩
  · intro i
    rcases hL i with ⟨a,ha⟩ | hi
    · exact Or.inl ⟨e a, fun b => congrArg e (ha (e.symm b))⟩
    · exact Or.inr (fun b => (congrArg e (hi (e.symm b))).trans (e.apply_symm_apply b))
  · exact fun b => (congrArg e (hj (e.symm b))).trans (e.apply_symm_apply b)

private theorem dense_one : DenseHJ (Fin 1) := by
  intro ε hε
  refine ⟨1, ?_⟩
  intro A hA
  refine ⟨fun a _ => a, ⟨fun _ => Or.inr (fun _ => rfl), 0, fun _ => rfl⟩, ?_⟩
  intro a
  by_contra ha
  have hz (w : W (Fin 1) 1) : ¬ A w := by
    rw [Subsingleton.elim w (fun _ => a)]
    exact ha
  have : den A = 0 := by simp [den, av, ind, hz]
  linarith

private theorem finset_density {Y : Type} [Fintype Y] (A : Finset Y) :
    den (fun x => x ∈ A) = A.card / (Fintype.card Y : ℝ) := by
  have hs : (∑ x, ind (x ∈ A)) = ∑ _x ∈ A, (1 : ℝ) := by
    rw [← sum_subset (subset_univ A) (f := fun x => ind (x ∈ A)) (by
      intro x _ hx
      simp [ind, hx])]
    exact sum_congr rfl (fun x hx => by simp [ind, hx])
  simp [den, av, hs]

/-- From the alphabet-extension step to the finite-set statement used
in the weighted-sumset argument. All variable slots use the same letter. -/
theorem dhj_of_step (h : ∀ (α : Type) [Fintype α] [Nonempty α],
    DenseHJ α → DenseHJ (Option α)) : Weighted.DHJ := by
  have hk' (k : ℕ) : DenseHJ (Fin (k+1)) := by
    induction k with
    | zero => exact dense_one
    | succ k ih => exact transport_dense (finSuccEquiv (k+1)).symm (h _ ih)
  intro k hk δ hδ
  have hd : DenseHJ (Fin k) := by
    cases k with
    | zero => contradiction
    | succ k => exact hk' k
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨n, hn⟩ := hd δ hδ
  refine ⟨n, ?_⟩
  intro A hA
  have hdA : δ ≤ den (fun w => w ∈ A) := by
    rw [finset_density, le_div_iff₀ (by positivity)]
    exact hA
  obtain ⟨L, ⟨hL, j, hj⟩, hmem⟩ := hn _ hdA
  let v (i : Fin n) : Option (Fin k) :=
    if ∀ a, L a i = a then none else some (L ⟨0,hk⟩ i)
  refine ⟨v, ⟨j, ite_eq_left hj⟩, ?_⟩
  intro a
  have heq : (fun i => (v i).getD a) = L a := by
    funext i
    unfold v
    split
    · rename_i hi
      exact (hi a).symm
    · rename_i hi
      obtain ⟨z, hz⟩ := (hL i).resolve_right hi
      exact (hz ⟨0,hk⟩).trans (hz a).symm
  rw [heq]
  exact hmem a

end
end Weighted.HJ

/-! ## Common sections of lines -/

namespace Weighted.HJ
open Finset
open scoped Classical
noncomputable section

/-! Simultaneously dense intersections on all lines of a subspace. -/

private lemma many_count {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z]
    (δ : ℝ) (hd : 0 < δ) (E : X → Y → Prop) (G : Z → Y → Prop)
    (hE : ∀ x, δ ≤ den (E x))
    (hc : ∀ y, δ/2 ≤ den (fun x => E x y) → ∃ z, G z y) :
    ∃ z, (δ/2) / (Fintype.card Z : ℝ) ≤ den (G z) := by
  have h₁ : δ ≤ av (fun y => den (fun x => E x y)) := by
    have h := av_mono hE
    rw [av_const] at h
    exact h.trans_eq (av_comm (fun x y => ind (E x y)))
  have bound (y : Y) : den (fun x => E x y) ≤ δ/2 + ∑ z, ind (G z y) := by
    by_cases h : δ/2 ≤ den (fun x => E x y)
    · obtain ⟨z,hz⟩ := hc y h
      have hbot : 1 ≤ ∑ z, ind (G z y) := by
        simpa only [ind,ite_eq_left hz] using
          single_le_sum (f := fun z => ind (G z y)) (fun i _ => ind_nonneg _) (mem_univ z)
      exact (den_le_one _).trans (hbot.trans (le_add_of_nonneg_left (by positivity)))
    · exact (lt_of_not_ge h).le.trans
        (le_add_of_nonneg_right (sum_nonneg fun z _ => ind_nonneg _))
  have h₂ := h₁.trans (av_mono bound)
  rw [av_add,av_const] at h₂
  have heq : av (fun y => ∑ z, ind (G z y)) = ∑ z, den (G z) := by
    unfold den av
    rw [sum_comm,sum_div]
  rw [heq] at h₂
  have h₃ : (∑ _ : Z, δ/2/(Fintype.card Z:ℝ)) ≤ ∑ z, den (G z) := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]
    linarith
  obtain ⟨z,_,hz⟩ := exists_le_of_sum_le univ_nonempty h₃
  exact ⟨z,hz⟩

variable {α : Type} {r m n : ℕ}

private def many_fill (v : W (Option α) r) (a : α) : W (Option α) r :=
  fun i => some ((v i).getD a)

/-- A variable coordinate encodes the whole line, including when
the old alphabet has only one letter. -/
private lemma many_encode (a₀ : α) {L : α → W α r} (hl : IsLine L) :
    ∃ v : W (Option α) r, (∃ i, v i = none) ∧ ∀ a, dropNew a v = L a := by
  let v : W (Option α) r := fun i =>
    if ∀ a, L a i = a then none else some (L a₀ i)
  obtain ⟨i,hi⟩ := hl.2
  refine ⟨v,⟨i,by simp [v,hi]⟩,?_⟩
  intro a
  funext j
  by_cases h : ∀ a, L a j = a
  · simp [dropNew,v,h]
  · obtain ⟨b,hb⟩ := (hl.1 j).resolve_right h
    simp only [dropNew,v,ite_eq_right h,Option.getD_some,hb]

private lemma many_commute (S : W (Option α) r → W (Option α) n)
    (hs : IsSpace S) (hc : ∀ i, ∃ x, S x i ≠ none)
    (v : W (Option α) r) (a : α) :
    many_fill (S v) a = S (many_fill v a) := by
  funext i
  rcases hs.1 i with ⟨x,hx⟩ | ⟨j,hj⟩
  · obtain ⟨w,hw⟩ := hc i
    rw [hx] at hw
    cases x with
    | none => exact (hw rfl).elim
    | some b => simp [many_fill,hx]
  · simp [many_fill,hj]

private lemma many_tail (a₀ : α) :
    IsSpace (fun v : W (Option α) m => Fin.append (fun _ : Fin r => some a₀) v) := by
  constructor
  · intro i
    cases i using Fin.addCases with
    | left i => exact Or.inl ⟨some a₀,fun _ => Fin.append_left _ _ i⟩
    | right i => exact Or.inr ⟨i,fun _ => Fin.append_right _ _ i⟩
  · exact fun j => ⟨Fin.natAdd r j,fun _ => Fin.append_right _ _ _⟩

private lemma many_fill_append (v : W (Option α) r) (w : W (Option α) m) (a : α) :
    many_fill (Fin.append v w) a = Fin.append (many_fill v a) (many_fill w a) := by
  funext i
  cases i using Fin.addCases <;> simp [many_fill]

/-- The common positive density is independent of both the desired
dimension and the dimension of the suffix events. -/
theorem many [Fintype α] [Nonempty α] (h : DenseHJ α)
    (gr : ∀ m : ℕ, ∃ n : ℕ, ∀ c : W (Option α) n → Bool,
      ∃ S : W (Option α) m → W (Option α) n, IsSpace S ∧
        (∀ i, ∃ x, S x i ≠ none) ∧ ∃ b, ∀ v, (∃ i, v i = none) → c (S v) = b)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ m : ℕ, ∃ n : ℕ,
      ∀ (t : ℕ) (A : W (Option α) n → W (Option α) t → Prop),
      (∀ x, δ ≤ den (A x)) → ∃ S : W (Option α) m → W (Option α) n,
        IsSpace S ∧ ∀ v : W (Option α) m, (∃ i, v i = none) →
        θ ≤ den (fun y => ∀ a : α, A (S (fun j => some ((v j).getD a))) y) := by
  obtain ⟨a₀⟩ := (inferInstance : Nonempty α)
  obtain ⟨r,hr⟩ := h (δ/2) (by positivity)
  let θ := (δ/2) / (Fintype.card (W (Option α) r) : ℝ)
  refine ⟨θ,by unfold θ; positivity,?_⟩
  intro m
  obtain ⟨n,hn⟩ := gr (r+m)
  refine ⟨n,?_⟩
  intro t A hA
  let target (v : W (Option α) n) := den (fun y => ∀ a : α, A (many_fill v a) y)
  let c (v : W (Option α) n) := decide (θ ≤ target v)
  obtain ⟨S,hs,hc,b,hb⟩ := hn c
  let C (k : ℕ) : W (Option α) k := fun _ => some a₀
  let E (x : W α r) := A (S (Fin.append (some ∘ x) (C m)))
  let G (v : W (Option α) r) (y : W (Option α) t) :=
    (∃ i, v i = none) ∧ ∀ a : α, E (dropNew a v) y
  have hcov (y : W (Option α) t) (hy : δ/2 ≤ den (fun x => E x y)) : ∃ v, G v y := by
    obtain ⟨L,hL,hh⟩ := hr _ hy
    obtain ⟨v,hv,he⟩ := many_encode a₀ hL
    exact ⟨v,hv,fun a => by rw [he]; exact hh a⟩
  obtain ⟨v,hv⟩ := many_count δ hd E G (fun _ => hA _) hcov
  have hmiss : ∃ i, v i = none := by
    by_contra hnone
    have hz : den (G v) = 0 := by simp [den,G,hnone,ind,av_const]
    rw [hz] at hv
    exact (not_le_of_gt (by positivity)) hv
  have hfix (k : ℕ) (a : α) : many_fill (C k) a = C k := by funext; simp [C,many_fill]
  have hb' : b = true := by
    obtain ⟨i,hi⟩ := hmiss
    rw [← hb (Fin.append v (C m)) ⟨Fin.castAdd m i,by rw [Fin.append_left,hi]⟩]
    apply decide_eq_true
    apply hv.trans
    unfold target den
    apply av_mono
    intro y
    simp only [many_commute S hs hc, many_fill_append, hfix]
    have equiv : G v y ↔ ∀ a : α, A (S (Fin.append (many_fill v a) (C m))) y :=
      ⟨fun h => h.2, fun h => ⟨⟨i,hi⟩,h⟩⟩
    rw [equiv]
  refine ⟨fun w => S (Fin.append (C r) w), hs.comp (many_tail a₀), ?_⟩
  rintro w ⟨i,hi⟩
  have hcol := hb (Fin.append (C r) w) ⟨Fin.natAdd r i,by rw [Fin.append_right,hi]⟩
  rw [hb'] at hcol
  have hgood : θ ≤ target (S (Fin.append (C r) w)) := of_decide_eq_true hcol
  unfold target at hgood
  simp only [many_commute S hs hc, many_fill_append, hfix] at hgood
  exact hgood

end
end Weighted.HJ

/-! ## Rare -/

namespace Weighted.HJ
open Finset Filter
open scoped Classical

private theorem rare_den_card {X : Type} [Fintype X] (A : X → Prop) [DecidablePred A] :
    den A = ((univ.filter A).card : ℝ) / Fintype.card X := by
  rw [den, av, ← sum_boole]
  apply congrArg (· / (Fintype.card X : ℝ))
  exact sum_congr rfl (fun i _ => by by_cases hi : A i <;> simp [ind, hi])

/-- Words omitting the new symbol are exactly the image of old words. -/
theorem old_word_density (α : Type) [Fintype α] (m : ℕ) :
    den (fun v : W (Option α) m => ¬ ∃ j, v j = none) =
      ((Fintype.card α : ℝ) / (Fintype.card α + 1)) ^ m := by
  let lift (x : W α m) : W (Option α) m := fun j => some (x j)
  have hinj : Function.Injective lift := by
    intro x y h
    exact funext fun j => Option.some.inj (congrFun h j)
  have heq : univ.filter (fun v : W (Option α) m => ¬ ∃ j, v j = none) =
      univ.image lift := by
    ext v
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨_, hv⟩
      have hg (j : Fin m) : ∃ a, some a = v j :=
        Option.ne_none_iff_exists.mp fun h => hv ⟨j,h⟩
      choose x hx using hg
      exact ⟨x, mem_univ _, funext hx⟩
    · rintro ⟨x, _, rfl⟩
      exact ⟨mem_univ _, by simp [lift]⟩
  rw [rare_den_card, heq, card_image_of_injective _ hinj, card_univ]
  simp only [W, Fintype.card_fun, Fintype.card_fin, Fintype.card_option, Nat.cast_pow,
    Nat.cast_add, Nat.cast_one, div_pow]

/-- The exceptional proportion is eventually below every fixed positive bound. -/
theorem rare (α : Type) [Fintype α] (ε : ℝ) (he : 0 < ε) :
    ∃ r : ℕ, ∀ m : ℕ, r ≤ m →
      den (fun v : W (Option α) m => ¬ ∃ j, v j = none) ≤ ε := by
  let p := (Fintype.card α : ℝ) / (Fintype.card α + 1)
  have hp : 0 ≤ p := by unfold p; positivity
  have hlt : p < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨r, hr⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hp hlt).eventually_lt_const he)
  exact ⟨r, fun m hm => (old_word_density α m).trans_le (hr m hm).le⟩

end Weighted.HJ

/-! ## Tiles -/

namespace Weighted.HJ
noncomputable section
open Finset
open scoped Classical

namespace TileProof

variable {X Y : Type} [Fintype X] [Fintype Y]

private theorem av_iff [Nonempty X] {f : X → ℝ} {d : ℝ} :
    d ≤ av f ↔ (∑ _x : X, d) ≤ ∑ x, f x := by
  have hc : 0 < (Fintype.card X : ℝ) := by positivity
  simp only [av, le_div_iff₀ hc, sum_const, card_univ, nsmul_eq_mul, mul_comm d]

private theorem av_swap (f : X → Y → ℝ) :
    av (fun x => av (f x)) = av (fun y => av (fun x => f x y)) := by
  unfold av
  rw [← sum_div, ← sum_div, sum_comm]
  ring

private theorem av_choice [Nonempty X] {d : ℝ} {f : X → ℝ} (h : d ≤ av f) :
    ∃ x, d ≤ f x := by
  obtain ⟨x, _, hx⟩ := exists_le_of_sum_le univ_nonempty (av_iff.mp h)
  exact ⟨x, hx⟩

private theorem den_bound [Nonempty X] (D : X → Prop) : den D ≤ 1 := by
  have hc : 0 < (Fintype.card X : ℝ) := by positivity
  rw [den, av, div_le_iff₀ hc]
  simpa using (sum_le_sum (s := univ) (f := fun x => ind (D x)) (g := fun _ => (1:ℝ))
    (fun i _ => by unfold ind; split <;> norm_num))

private theorem den_hit [Nonempty X] {D : X → Prop} (h : 0 < den D) : ∃ x, D x := by
  obtain ⟨x, hx⟩ := av_choice (f := fun x => ind (D x)) (d := den D) le_rfl
  by_contra! hn
  simp [ind, hn] at hx
  exact not_le_of_gt h hx

private theorem den_append {β : Type} [Fintype β] {r n : ℕ}
    (D : W β (r+n) → Prop) :
    den D = av (fun x : W β r => den (fun y : W β n => D (Fin.append x y))) := by
  unfold den av
  rw [← (Fin.appendEquiv r n).sum_comp, Fintype.sum_prod_type,
    ← Fintype.card_congr (Fin.appendEquiv (α := β) r n), Fintype.card_prod, Nat.cast_mul,
    ← sum_div]
  change (∑ x : W β r, ∑ y : W β n, ind (D (Fin.append x y))) / _ =
    (∑ x : W β r, ∑ y : W β n, ind (D (Fin.append x y))) / _ / _
  rw [div_div, mul_comm]

/-- If the mean is at least ε and some value is below ε/2, then another
value exceeds the mean by at least ε/(2·|X|). -/
private theorem boost [Nonempty X] (f : X → ℝ) {ε : ℝ} (hε : 0 < ε) (h : ε ≤ av f)
    (hb : ∃ x, f x < ε/2) :
    ∃ y, av f + ε/2/(Fintype.card X : ℝ) ≤ f y := by
  have hc : 0 < (Fintype.card X : ℝ) := by positivity
  let δ := ε/2/(Fintype.card X : ℝ)
  have hp : 0 < δ := by unfold δ; positivity
  by_contra! hn
  obtain ⟨x, hx⟩ := hb
  have hle := single_le_sum (f := fun y => av f + δ - f y)
    (fun y _ => sub_nonneg.mpr (hn y).le) (mem_univ x)
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_add] at hle
  have heq : (Fintype.card X : ℝ) * av f = ∑ y, f y := mul_div_cancel₀ _ hc.ne'
  rw [heq, show (Fintype.card X : ℝ) * δ = ε/2 from mul_div_cancel₀ _ hc.ne'] at hle
  linarith

variable {α : Type} {r n : ℕ}

/-- Extend an old-alphabet line using the single insensitive pair (a,none).
The test for a variable coordinate also works for one-letter alphabets. -/
private theorem extend_line (a : α) (A : W (Option α) r → Prop) (hi : Insens a A)
    (hl : HasLine (fun x : W α r => A (fun j => some (x j)))) : HasLine A := by
  obtain ⟨L, hL, hA⟩ := hl
  let M (x : Option α) (i : Fin r) :=
    if ∀ b, L b i = b then x else some (L a i)
  refine ⟨M, ⟨?_, ?_⟩, ?_⟩
  · intro i
    by_cases h : ∀ b, L b i = b
    · exact Or.inr (fun x => by simp [M, h])
    · exact Or.inl ⟨some (L a i), fun x => by simp [M, h]⟩
  · obtain ⟨i, h⟩ := hL.2
    exact ⟨i, fun x => by simp [M, h]⟩
  · intro x
    apply (hi _ (fun j => some (L (x.getD a) j)) _).mpr (hA _)
    funext i
    by_cases h : ∀ b, L b i = b
    · simp [dropNew, M, h]
    · obtain ⟨b, hb⟩ := (hL.1 i).resolve_right h
      simp [dropNew, M, h]
      simp [hb]

private theorem left_insens (a : α) {D : W (Option α) (r+n) → Prop} (hi : Insens a D)
    (y : W (Option α) n) : Insens a (fun x : W (Option α) r => D (Fin.append x y)) := by
  intro x x' h
  apply hi
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa [dropNew] using congrFun h j
  · intro j
    simp [dropNew]

private theorem right_insens (a : α) {D : W (Option α) (r+n) → Prop} (hi : Insens a D)
    (x : W (Option α) r) : Insens a (fun y : W (Option α) n => D (Fin.append x y)) := by
  intro y y' h
  apply hi
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [dropNew]
  · intro j
    simpa [dropNew] using congrFun h j

private theorem line_left {D : W α (r+n) → Prop} (y : W α n)
    (h : HasLine (fun x : W α r => D (Fin.append x y))) : HasLine D := by
  obtain ⟨L, ⟨hl, j, hj⟩, h⟩ := h
  refine ⟨fun a => Fin.append (L a) y, ⟨?_, Fin.castAdd n j, fun a => ?_⟩, h⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro k
      simpa only [Fin.append_left] using hl k
    · intro k
      exact Or.inl ⟨y k, fun a => Fin.append_right _ _ _⟩
  · simp only [Fin.append_left, hj]

private theorem line_right {D : W α (r+n) → Prop} (x : W α r)
    (h : HasLine (fun y : W α n => D (Fin.append x y))) : HasLine D := by
  obtain ⟨L, ⟨hl, j, hj⟩, h⟩ := h
  refine ⟨fun a => Fin.append x (L a), ⟨?_, Fin.natAdd r j, fun a => ?_⟩, h⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro k
      exact Or.inl ⟨x k, fun a => Fin.append_left _ _ _⟩
    · intro k
      simpa only [Fin.append_right] using hl k
  · simp only [Fin.append_right, hj]

variable [Fintype α] [Nonempty α]

/-- A deficient old-alphabet prefix must exist, or averaging in the opposite
order gives an old-alphabet line, which then extends to a full line. -/
private theorem deficient (a : α) {ε : ℝ}
    (hr : ∀ A : W α r → Prop, ε/2 ≤ den A → HasLine A)
    (D : W (Option α) (r+n) → Prop) (hi : Insens a D) (hbad : ¬ HasLine D) :
    ∃ x : W (Option α) r, den (fun y : W (Option α) n => D (Fin.append x y)) < ε/2 := by
  by_contra! h
  let f (x : W α r) (y : W (Option α) n) := ind (D (Fin.append (fun i => some (x i)) y))
  have hmean : ε/2 ≤ av (fun x => av (f x)) := by
    exact av_iff.mpr (sum_le_sum (fun x _ => h (fun i => some (x i))))
  rw [av_swap f] at hmean
  obtain ⟨y, hy⟩ := av_choice hmean
  exact hbad (line_left y (extend_line a _ (left_insens a hi y) (hr _ hy)))

/-- Each failed block search raises density on a smaller insensitive fibre
by the same positive amount. This finite iteration avoids a supremum. -/
theorem insensitive_line (h : DenseHJ α) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (a : α) (D : W (Option α) N → Prop),
      Insens a D → ε ≤ den D → HasLine D := by
  obtain ⟨r, hr⟩ := h (ε/2) (by positivity)
  let δ := ε/2/(Fintype.card (W (Option α) r) : ℝ)
  have hp : 0 < δ := by unfold δ; positivity
  have it (k : ℕ) : ∃ N : ℕ, ∀ (a : α) (D : W (Option α) N → Prop),
      Insens a D → ε ≤ den D → ¬ HasLine D → den D + k*δ ≤ 1 := by
    induction k with
    | zero => exact ⟨0, fun _ D _ _ _ => by simpa using den_bound D⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨r+n, fun a D hi hd hb => ?_⟩
      let f (x : W (Option α) r) := den (fun y : W (Option α) n => D (Fin.append x y))
      have heq : den D = av f := den_append D
      obtain ⟨x, hx⟩ := boost f hε (hd.trans_eq heq) (deficient a hr D hi hb)
      change av f + δ ≤ f x at hx
      have hh : ε ≤ f x := by linarith
      have hb' := hn a _ (right_insens a hi x) hh (fun hl => hb (line_right x hl))
      change f x + k*δ ≤ 1 at hb'
      push_cast
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (1/δ)
  obtain ⟨N, hN⟩ := it k
  refine ⟨N, fun a D hi hd => ?_⟩
  by_contra hb
  have hbig := (div_lt_iff₀ hp).mp hk
  linarith [hN a D hi hd hb]

/-- A finite family covering the dense fibres has one member occurring
on a positive proportion of all tails. -/
private theorem pigeon [Nonempty X] [Nonempty Y] {ε : ℝ}
    (hε : 0 < ε) (f : X → ℝ) (P : Y → X → Prop)
    (hd : ε ≤ av f) (hb : ∀ x, f x ≤ 1)
    (hc : ∀ x, ε/2 ≤ f x → ∃ y, P y x) :
    ∃ y, ε/2/(Fintype.card Y : ℝ) ≤ den (P y) := by
  have hs (x : X) : f x ≤ ε/2 + ∑ y, ind (P y x) := by
    have hn (y : Y) (_ : y ∈ (univ : Finset Y)) : 0 ≤ ind (P y x) := by
      unfold ind
      split <;> norm_num
    by_cases h : ε/2 ≤ f x
    · obtain ⟨y, hy⟩ := hc x h
      have hsum : 1 ≤ ∑ y', ind (P y' x) := by
        simpa [ind, hy] using single_le_sum (f := fun y' => ind (P y' x)) hn (mem_univ y)
      linarith [hb x]
    · linarith [sum_nonneg hn]
  have htot : ε/2 ≤ ∑ y, den (P y) := by
    have hx : 0 < (Fintype.card X : ℝ) := by positivity
    have hi := (av_iff.mp hd).trans (sum_le_sum (fun x _ => hs x))
    rw [sum_add_distrib, sum_comm, sum_const, sum_const, card_univ, nsmul_eq_mul,
      nsmul_eq_mul] at hi
    unfold den av
    rw [← sum_div, le_div_iff₀ hx]
    linarith
  exact av_choice (f := fun y => den (P y))
    (div_le_div_of_nonneg_right htot (by positivity))

private theorem dense_line_family (a : α) {ε : ℝ} (hε : 0 < ε)
    (hr : ∀ (a : α) (D : W (Option α) r → Prop), Insens a D → ε/2 ≤ den D → HasLine D)
    (D : W (Option α) (r+n) → Prop) (hi : Insens a D) (hd : ε ≤ den D) :
    ∃ L : Option α → W (Option α) r, IsLine L ∧
      ε/2/(Fintype.card (Option α → W (Option α) r) : ℝ) ≤
        den (fun y : W (Option α) n => ∀ b, D (Fin.append (L b) y)) := by
  let f (y : W (Option α) n) := den (fun x : W (Option α) r => D (Fin.append x y))
  let P (L : Option α → W (Option α) r) (y : W (Option α) n) :=
    IsLine L ∧ ∀ b, D (Fin.append (L b) y)
  have heq : den D = av f := by
    rw [den_append]
    exact av_swap (fun x y => ind (D (Fin.append x y)))
  obtain ⟨L, hL⟩ := pigeon hε f P (hd.trans_eq heq) (fun y => den_bound _)
    (fun y hy => hr a _ (left_insens a hi y) hy)
  obtain ⟨_, hline, _⟩ := den_hit (D := P L) (lt_of_lt_of_le (by positivity) hL)
  exact ⟨L, hline, by simpa only [P, hline, true_and] using hL⟩

private theorem join_line_space {β : Type} {m : ℕ} {L : β → W β r}
    {S : W β m → W β n} (hl : IsLine L) (hs : IsSpace S) :
    IsSpace (fun x : W β (m+1) => Fin.append (L (x 0)) (S (fun j => x j.succ))) := by
  constructor
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro k
      rcases hl.1 k with ⟨b, hb⟩ | h
      · exact Or.inl ⟨b, fun x => by simp [hb]⟩
      · exact Or.inr ⟨0, fun x => by simp [h]⟩
    · intro k
      rcases hs.1 k with ⟨b, hb⟩ | ⟨j, hj⟩
      · exact Or.inl ⟨b, fun x => by simp [hb]⟩
      · exact Or.inr ⟨j.succ, fun x => by simp [hj]⟩
  · intro j
    refine Fin.cases ?_ ?_ j
    · obtain ⟨i, hi⟩ := hl.2
      exact ⟨Fin.castAdd n i, fun x => by simp [hi]⟩
    · intro k
      obtain ⟨i, hi⟩ := hs.2 k
      exact ⟨Fin.natAdd r i, fun x => by simp [hi]⟩

end TileProof
open TileProof

/-- The density Hales–Jewett theorem for the old alphabet suffices to find
an arbitrary-dimensional subspace inside every dense insensitive set on
the enlarged alphabet. No density theorem on the enlarged alphabet is used. -/
theorem tiles_of_dense {α : Type} [Fintype α] [Nonempty α] (h : DenseHJ α) : Tiles α := by
  intro m
  induction m with
  | zero =>
    intro ε hε
    refine ⟨0, fun _ D _ hd => ?_⟩
    obtain ⟨x, hx⟩ := den_hit (lt_of_lt_of_le hε hd)
    exact ⟨fun _ => x, ⟨fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩, fun _ => hx⟩
  | succ m ih =>
    intro ε hε
    obtain ⟨r, hr⟩ := insensitive_line h (ε/2) (by positivity)
    obtain ⟨n, hn⟩ := ih (ε/2/(Fintype.card (Option α → W (Option α) r) : ℝ)) (by positivity)
    refine ⟨r+n, fun a D hi hd => ?_⟩
    obtain ⟨L, hL, hden⟩ := dense_line_family a hε hr D hi hd
    have htail : Insens a (fun y : W (Option α) n => ∀ b, D (Fin.append (L b) y)) := by
      intro y z heq
      exact forall_congr' fun b => right_insens a hi (L b) y z heq
    obtain ⟨S, hS, hD⟩ := hn a _ htail hden
    exact ⟨_, join_line_space hL hS, fun x => hD (fun j => x j.succ) (x 0)⟩

end
end Weighted.HJ

/-! ## Bound -/

namespace Weighted.HJ

noncomputable section
open scoped Classical
open Finset

namespace Tiling

variable {α : Type} [Fintype α] {m n r : ℕ} {β : ℝ}

private theorem one_card (X : Type) [Fintype X] [Nonempty X] :
    1 ≤ (Fintype.card X : ℝ) := by
  exact_mod_cast (show 1 ≤ Fintype.card X from Fintype.card_pos)

private theorem sum_av_le {X : Type} [Fintype X] [Nonempty X] {f : X → ℝ}
    (h : av f ≤ 0) : ∑ x, f x ≤ 0 := by
  unfold av at h
  rwa [div_le_iff₀ (by positivity), zero_mul] at h

/-- Choose the discarded tile as a function of the prefix section alone.
This choice is made before the test function is supplied, so equal sections
always have equal remainders. -/
theorem cut (a : α) (hβ : 0 < β)
    (tile : ∀ D : W (Option α) r → Prop, Insens a D → β ≤ den D →
      ∃ S : W (Option α) m → W (Option α) r, IsSpace S ∧ ∀ x, D (S x)) :
    ∀ D : W (Option α) r → Prop, ∃ R : W (Option α) r → Prop,
      Insens a D →
      den R - β ≤ (1 - 1 / (Fintype.card (W (Option α) r) : ℝ)) * (den D - β) ∧
      ∀ f : W (Option α) r → ℝ,
        (∀ S : W (Option α) m → W (Option α) r, IsSpace S → av (fun x => f (S x)) ≤ 0) →
        av (fun x => ind (D x) * f x) ≤ av (fun x => ind (R x) * f x) := by
  intro D
  let C := (Fintype.card (W (Option α) r) : ℝ)
  have hc : 0 < C := by unfold C; positivity
  by_cases hs : Insens a D ∧ β ≤ den D
  · obtain ⟨S,hS,hD⟩ := tile D hs.1 hs.2
    have hinj := hS.injective
    let A := univ.image S
    have ha : ∀ x ∈ A, D x := by
      intro x hx
      obtain ⟨u,_,rfl⟩ := mem_image.mp hx
      exact hD u
    let R := fun x => D x ∧ x ∉ A
    have part (f : W (Option α) r → ℝ) :
        (∑ x, ind (D x) * f x) = (∑ x, ind (R x) * f x) + ∑ y, f (S y) := by
      rw [← sum_image hinj.injOn]
      have eq : ∑ x ∈ A, f x = ∑ x, if x ∈ A then f x else 0 := by
        rw [← sum_filter]
        simp
      rw [eq,← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      by_cases hx : x ∈ A
      · simp [ind,R,hx,ha x hx]
      · simp [ind,R,hx]
    refine ⟨R,fun _ => ⟨?_,?_⟩⟩
    · have ht := part (fun _ => 1)
      simp only [mul_one,sum_const,card_univ,nsmul_eq_mul] at ht
      have he : den D = den R + Fintype.card (W (Option α) m) / C := by
        unfold den av
        rw [ht,add_div]
      have hle : den D - β ≤ Fintype.card (W (Option α) m) := by
        linarith [den_le_one D,one_card (W (Option α) m)]
      have hv := div_le_div_of_nonneg_right hle hc.le
      change den R - β ≤ (1 - 1/C)*(den D-β)
      rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul]
      linarith
    · intro f hf
      unfold av
      rw [part]
      exact div_le_div_of_nonneg_right
        (add_le_of_nonpos_right (sum_av_le (hf S hS))) hc.le
  · refine ⟨D,fun hD => ⟨?_,fun _ _ => le_rfl⟩⟩
    have hlt : den D < β := lt_of_not_ge fun h => hs ⟨hD,h⟩
    rw [sub_mul,one_mul]
    have h := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 / C by positivity)
      (sub_nonpos.mpr hlt.le)
    unfold C at h
    linarith

omit [Fintype α] in
private theorem drop_append (a : α) (x : W (Option α) r) (y : W (Option α) n) :
    dropNew a (Fin.append x y) = Fin.append (dropNew a x) (dropNew a y) := by
  funext i
  cases i using Fin.addCases <;> simp [dropNew]

omit [Fintype α] in
private theorem left_space {S : W α m → W α r} (hS : IsSpace S) (y : W α n) :
    IsSpace (fun w => Fin.append (S w) y) := by
  constructor
  · intro i
    cases i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hS.1 i
    | right i => exact Or.inl ⟨y i,fun w => Fin.append_right _ _ _⟩
  · intro j
    obtain ⟨i,hi⟩ := hS.2 j
    exact ⟨Fin.castAdd n i,fun w => (Fin.append_left _ _ _).trans (hi w)⟩

omit [Fintype α] in
private theorem right_space {S : W α m → W α n} (hS : IsSpace S) (x : W α r) :
    IsSpace (fun w => Fin.append x (S w)) := by
  constructor
  · intro i
    cases i using Fin.addCases with
    | left i => exact Or.inl ⟨x i,fun w => Fin.append_left _ _ _⟩
    | right i => simpa only [Fin.append_right] using hS.1 i
  · intro j
    obtain ⟨i,hi⟩ := hS.2 j
    exact ⟨Fin.natAdd r i,fun w => (Fin.append_right _ _ _).trans (hi w)⟩

private theorem affine {X : Type} [Fintype X] [Nonempty X] (ρ β : ℝ) (g : X → ℝ) :
    av (fun x => β + ρ*(g x - β)) = β + ρ*(av g - β) := by
  rw [av_add, av_mul, av_sub, av_const]

/-- Each block contracts the excess density over β by the same factor.
The removed tiles contribute nonpositively. -/
theorem iterate (hβ : 0 < β)
    (tile : ∀ (a : α) (D : W (Option α) r → Prop), Insens a D → β ≤ den D →
      ∃ S : W (Option α) m → W (Option α) r, IsSpace S ∧ ∀ x, D (S x))
    (t : ℕ) :
    ∃ n : ℕ, ∀ (a : α) (D : W (Option α) n → Prop) (f : W (Option α) n → ℝ),
      Insens a D → (∀ x, f x ≤ 1) →
      (∀ S : W (Option α) m → W (Option α) n, IsSpace S → av (fun x => f (S x)) ≤ 0) →
      av (fun x => ind (D x) * f x) ≤
        β + (1 - 1 / (Fintype.card (W (Option α) r) : ℝ))^t * (den D - β) := by
  let ρ := 1 - 1 / (Fintype.card (W (Option α) r) : ℝ)
  have hp : 0 ≤ ρ := sub_nonneg.mpr (div_le_self zero_le_one (one_card _))
  induction t with
  | zero =>
    refine ⟨0,fun a D f _ hf _ => ?_⟩
    rw [pow_zero,one_mul,add_sub_cancel]
    exact av_mono fun x => mul_le_of_le_one_right (ind_nonneg _) (hf x)
  | succ t ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨r+n,?_⟩
    intro a D f hi hf hs
    choose G hG using cut a hβ (tile a)
    let A (y : W (Option α) n) (x : W (Option α) r) := D (Fin.append x y)
    let R (y : W (Option α) n) := G (A y)
    have hA (y : W (Option α) n) : Insens a (A y) := by
      intro u v he
      apply hi
      rw [drop_append,drop_append,he]
    have hR (x : W (Option α) r) : Insens a (fun y => R y x) := by
      intro u v he
      have eq : A u = A v := by
        funext z
        apply propext
        apply hi
        rw [drop_append,drop_append,he]
      simp only [R,eq]
    have hden : av (fun x => den (fun y => R y x)) ≤ β + ρ*(den D - β) := by
      have hd : den D = av (fun y => den (A y)) := by
        rw [den_append]
        exact av_comm (fun x y => ind (D (Fin.append x y)))
      rw [hd, ← affine]
      calc
        _ = av (fun y => den (R y)) := av_comm (fun x y => ind (R y x))
        _ ≤ _ := av_mono fun y => by
          have h : den (R y) - β ≤ ρ*(den (A y)-β) := (hG (A y) (hA y)).1
          exact (sub_le_iff_le_add'.mp h)
    calc
      _ = av (fun y => av (fun x => ind (A y x) * f (Fin.append x y))) := by
        rw [av_append]
        exact av_comm (fun x y => ind (D (Fin.append x y)) * f (Fin.append x y))
      _ ≤ av (fun y => av (fun x => ind (R y x) * f (Fin.append x y))) := by
        apply av_mono
        intro y
        exact (hG (A y) (hA y)).2 (fun x => f (Fin.append x y))
          (fun S hS => hs _ (left_space hS y))
      _ = av (fun x => av (fun y => ind (R y x) * f (Fin.append x y))) :=
        av_comm (fun y x => ind (R y x) * f (Fin.append x y))
      _ ≤ av (fun x => β + ρ^t * (den (fun y => R y x) - β)) := by
        apply av_mono
        intro x
        exact hn a _ (fun y => f (Fin.append x y)) (hR x) (fun _ => hf _)
          (fun S hS => hs _ (right_space hS x))
      _ = β + ρ^t * (av (fun x => den (fun y => R y x)) - β) := affine _ _ _
      _ ≤ β + ρ^t * ((β + ρ*(den D - β)) - β) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hden _) (pow_nonneg hp _)) _
      _ = β + ρ^(t+1) * (den D - β) := by ring

end Tiling

/-- An insensitive set can be discarded up to ε when every m-space
has nonpositive mean. No lower bound on f is needed. -/
theorem insensitive_bound {α : Type} [Fintype α] [Nonempty α]
    (ht : Tiles α) (m : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ n : ℕ, ∀ (a : α) (D : W (Option α) n → Prop) (f : W (Option α) n → ℝ),
      Insens a D → (∀ x, f x ≤ 1) →
      (∀ S : W (Option α) m → W (Option α) n, IsSpace S → av (fun x => f (S x)) ≤ 0) →
      av (fun x => ind (D x) * f x) ≤ ε := by
  have hβ : 0 < ε/2 := by positivity
  obtain ⟨r,h⟩ := ht m (ε/2) hβ
  let ρ := 1 - 1 / (Fintype.card (W (Option α) r) : ℝ)
  have hlo : 0 ≤ ρ := sub_nonneg.mpr (div_le_self zero_le_one (Tiling.one_card _))
  have hhi : ρ < 1 := sub_lt_self _ (by positivity)
  obtain ⟨t, ht'⟩ := exists_pow_lt_of_lt_one hβ hhi
  obtain ⟨n,hn⟩ := Tiling.iterate hβ h t
  refine ⟨n,fun a D f hi hf hs => (hn a D f hi hf hs).trans ?_⟩
  have hD : den D - ε/2 ≤ 1 := (sub_le_self _ hβ.le).trans (den_le_one D)
  have hh := mul_le_of_le_one_right (pow_nonneg hlo t) hD
  change ε/2 + ρ^t * (den D - ε/2) ≤ ε
  linarith

end
end Weighted.HJ

/-! ## Union -/

namespace Weighted.HJ
noncomputable section
open scoped Classical
variable {α β : Type} {m n : ℕ}

theorem lift_line {S : W β m → W β n} (hs : IsSpace S)
    {A : W β n → Prop} (h : HasLine (fun x => A (S x))) : HasLine A := by
  obtain ⟨L,⟨hl,j,hj⟩,ha⟩ := h
  refine ⟨fun a => S (L a), ⟨?_, ?_⟩, ha⟩
  · intro i
    rcases hs.1 i with ⟨a,hc⟩ | ⟨k,hk⟩
    · exact .inl ⟨a,fun x => hc _⟩
    · rcases hl k with ⟨a,hc⟩ | hv
      · exact .inl ⟨a,fun x => (hk _).trans (hc x)⟩
      · exact .inr (fun x => (hk _).trans (hv x))
  · obtain ⟨i,hi⟩ := hs.2 j
    exact ⟨i,fun x => (hi _).trans (hj x)⟩

theorem prefix_space (y : W β n) : IsSpace (fun x : W β m => Fin.append x y) := by
  constructor
  · intro i
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · exact .inr ⟨j, fun x => by simp⟩
    · exact .inl ⟨y k, fun x => by simp⟩
  · exact fun j => ⟨Fin.castAdd n j,fun x => by simp⟩

theorem restrict_insens {a : α} {D : W (Option α) n → Prop} (hd : Insens a D)
    {S : W (Option α) m → W (Option α) n} (hs : IsSpace S) :
    Insens a (fun x => D (S x)) := by
  intro x y h
  apply hd
  funext i
  unfold dropNew
  rcases hs.1 i with ⟨b,hb⟩ | ⟨j,hj⟩
  · rw [hb,hb]
  · rw [hj,hj]
    exact congrFun h j

variable [Fintype α]

def Upper (δ ε : ℝ) (s : Finset α) (n : ℕ) : Prop :=
  ∀ (A : W (Option α) n → Prop), ¬ HasLine A →
    ∀ (D : α → W (Option α) n → Prop), (∀ a, Insens a (D a)) → ∀ p : Prop,
    av (fun x => ind (p ∨ ∃ a ∈ s, ¬ D a x) * (ind (A x) - δ)) ≤ ε

theorem upper_pad {δ ε : ℝ} {s : Finset α} (h : Upper δ ε s m) (r : ℕ) :
    Upper δ ε s (m+r) := by
  intro A ha D hd p
  rw [av_append, av_comm]
  refine (av_mono (g := fun _ => ε) ?_).trans_eq (av_const _)
  intro y
  exact h _ (fun l => ha (lift_line (prefix_space y) l))
    (fun a x => D a (Fin.append x y)) (fun a => restrict_insens (hd a) (prefix_space y)) p

/-- Bound the excess density on the complement of an intersection of
insensitive sets. We partition according to a single letter at each step. -/
theorem union_bound [Nonempty α] (ht : Tiles α) {δ : ℝ} (hd : 0 < δ)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ A : W (Option α) n → Prop, ¬ HasLine A → den A ≤ δ + ε)
    (s : Finset α) (ε : ℝ) (he : 0 < ε) : ∃ m, Upper δ ε s m := by
  induction s using Finset.induction_on generalizing ε with
  | empty =>
    obtain ⟨n,hn⟩ := hu ε he
    refine ⟨n,fun A ha _ _ p => ?_⟩
    by_cases h : p
    · simp only [h, true_or, show ind True = 1 by simp [ind], one_mul, av_sub, av_const]
      have hh := hn A ha
      unfold den at hh
      linarith
    · simpa [h, ind, av_const] using he.le
  | @insert a s _ ih =>
    let e := ε / 3
    have ep : 0 < e := by unfold e; positivity
    obtain ⟨m,hm⟩ := ih e ep
    obtain ⟨n,hn⟩ := insensitive_bound ht m e ep
    refine ⟨n,fun A ha D hD p => ?_⟩
    let f (q : Prop) (x : W (Option α) n) :=
      ind (q ∨ ∃ b ∈ s, ¬ D b x) * (ind (A x) - δ) - e
    have bound (q : Prop) (B : W (Option α) n → Prop) (hb : Insens a B) :
        av (fun x => ind (B x) * f q x) ≤ e := by
      apply hn a B (f q) hb
      · intro x
        unfold f ind
        split_ifs <;> linarith
      · intro S hs
        unfold f
        rw [av_sub, av_const]
        exact sub_nonpos.mpr (hm _ (fun l => ha (lift_line hs l))
          (fun b x => D b (S x)) (fun b => restrict_insens (hD b) hs) q)
    have b₁ := bound p (D a) (hD a)
    have b₂ := bound True (fun x => ¬ D a x) (fun x y h => not_congr (hD a x y h))
    have heq (x : W (Option α) n) :
        ind (p ∨ ∃ b ∈ insert a s, ¬ D b x) * (ind (A x) - δ) =
        ind (D a x) * f p x + ind (¬D a x) * f True x + e := by
      by_cases h : D a x <;> simp [f, ind, h]
    simp_rw [heq]
    rw [av_add, av_add, av_const]
    linarith [show 3 * e = ε by unfold e; ring]

end
end Weighted.HJ

/-! ## Induction on the size of the alphabet -/

namespace Weighted.HJ
noncomputable section
open scoped Classical
variable {α : Type} {m : ℕ}

/-- If v uses the new letter, its old-letter replacements and v itself
constitute a line. -/
theorem exclude_new {B : W (Option α) m → Prop} (h : ¬ HasLine B)
    (v : W (Option α) m) (hv : ∃ i, v i = none)
    (hC : ∀ a : α, B (fun j => some ((v j).getD a))) : ¬ B v := by
  intro hb
  let L (a : Option α) : W (Option α) m := fun i => (v i).elim a some
  apply h
  refine ⟨L, ⟨?_, ?_⟩, ?_⟩
  · intro i
    cases e : v i with
    | none => exact .inr fun a => by simp [L,e]
    | some b => exact .inl ⟨some b, fun a => by simp [L,e]⟩
  · obtain ⟨i,hi⟩ := hv
    exact ⟨i,fun a => by simp [L,hi]⟩
  · rintro (_ | a)
    · have hh : L none = v := by funext i; cases e : v i <;> simp [L,e]
      rwa [hh]
    · have hh : L (some a) = (fun j => some ((v j).getD a)) := by
        funext i
        cases e : v i <;> simp [L,e]
      rw [hh]
      exact hC a

/-- The averaged density increment, before selecting any particular tail.
This avoids losing constants in a separate selection of good tails. -/
theorem dense_succ [Fintype α] [Nonempty α] (h : DenseHJ α) : DenseHJ (Option α) := by
  by_contra bad
  obtain ⟨δ,hd,hd',hu,hp⟩ := extremal bad
  obtain ⟨θ,hθ,hm⟩ := many h (gr α) (δ/2) (by positivity)
  let u := min θ 1
  have up : 0 < u := lt_min hθ zero_lt_one
  have ub : u ≤ 1 := min_le_right _ _
  let ε := δ * u / 5
  have ep : 0 < ε := by unfold ε; positivity
  obtain ⟨d,hb⟩ := union_bound (tiles_of_dense h) hd hu Finset.univ ε ep
  obtain ⟨r,hr⟩ := rare α ε ep
  let M := d + r
  have rareM := hr M (by unfold M; omega)
  have bound : Upper δ ε (Finset.univ : Finset α) M := upper_pad hb r
  obtain ⟨n,hn⟩ := hm M
  obtain ⟨t,A,ha,hA⟩ := hp n ε ep
  obtain ⟨S,hs,hS⟩ := hn t (fun x y => A (Fin.append x y))
    (fun x => le_trans (by unfold ε; nlinarith) (hA x))
  let B (y : W (Option α) t) (x : W (Option α) M) := A (Fin.append (S x) y)
  have hB (y) : ¬ HasLine (B y) := fun l => ha (lift_line ((prefix_space y).comp hs) l)
  let D (y : W (Option α) t) (a : α) (x : W (Option α) M) :=
    B y (fun j => some ((x j).getD a))
  have hD (y a) : Insens a (D y a) := by
    intro x z hx
    change B y (fun j => some (dropNew a x j)) ↔ B y (fun j => some (dropNew a z j))
    rw [hx]
  let C (x : W (Option α) M) (y : W (Option α) t) := ∀ a, D y a x
  let f (x : W (Option α) M) (y : W (Option α) t) :=
    ind (¬ C x y) * (ind (B y x) - δ)
  have high : av (fun x => av (f x)) ≤ ε := by
    rw [av_comm]
    refine (av_mono (g := fun _ => ε) ?_).trans_eq (av_const _)
    intro y
    simpa only [f,C, Finset.mem_univ, true_and, false_or, not_forall] using
      bound (B y) (hB y) (D y) (hD y) False
  let inactive (x : W (Option α) M) := ¬ ∃ i, x i = none
  have low (x : W (Option α) M) :
      δ * u - ε - 2 * ind (inactive x) ≤ av (f x) := by
    have key : δ - ε ≤ av (fun y => ind (B y x)) := hA (S x)
    by_cases hx : ∃ i, x i = none
    · have mass : u ≤ av (fun y => ind (C x y)) := (min_le_left _ _).trans (hS x hx)
      have eq (y) : f x y = (ind (B y x) - δ) + δ * ind (C x y) := by
        by_cases hc : C x y
        · have hbx := exclude_new (hB y) x hx hc
          simp [f,ind,hc,hbx]
        · simp [f,ind,hc]
      rw [show ind (inactive x) = 0 by simp [ind,inactive,hx]]
      rw [show f x = _ from funext eq]
      rw [av_add,av_sub,av_const,av_mul]
      nlinarith
    · have HH : av (fun y => ind (B y x) - δ - 1) ≤ av (f x) := by
        apply av_mono
        intro y
        unfold f ind
        split_ifs <;> linarith
      rw [av_sub,av_const,av_sub,av_const] at HH
      rw [show ind (inactive x) = 1 by simp [ind,inactive,hx]]
      nlinarith
  have hh := (av_mono low).trans high
  rw [av_sub,av_const,av_mul] at hh
  change av (fun x => ind (inactive x)) ≤ ε at rareM
  linarith [show 5 * ε = δ * u by unfold ε; ring]

end
end Weighted.HJ

namespace Weighted

/-- Finite density Hales–Jewett, by induction on the alphabet. -/
theorem density_hales_jewett : DHJ := HJ.dhj_of_step (fun _ _ _ => HJ.dense_succ)

end Weighted

namespace Weighted

open Finset

/-- Average over translates of the digit sum. Choosing the interval large
enough to contain every digit sum avoids any wrap-around. -/
theorem szemeredi_of_dhj (h : DHJ) : Szemeredi := by
  classical
  intro L H hL hH
  obtain ⟨n,hn⟩ := h L hL (1 / (2 * H : ℝ)) (by positivity)
  let b := n * L + 1
  have hb : 0 < b := by unfold b; omega
  refine ⟨b,hb,?_⟩
  intro A hA
  let S (w : Fin n → Fin L) := ∑ i, (w i).val
  have hs (w : Fin n → Fin L) : S w ≤ b := by
    have h' : S w ≤ ∑ _i : Fin n, L := sum_le_sum fun i _ => (w i).isLt.le
    exact h'.trans (show (∑ _i : Fin n, L) ≤ b by simp [b])
  let t (w : Fin n → Fin L) (x : Fin b) := x.val + (b - S w)
  let R := range (2 * b)
  let F (m : ℕ) := univ.filter (fun w => m ∈ A.image (t w))
  have hsum : ∑ m ∈ R, (F m).card = Fintype.card (Fin n → Fin L) * A.card := by
    calc
      _ = ∑ m ∈ R, ∑ w : Fin n → Fin L, if m ∈ A.image (t w) then 1 else 0 := by
          simp [F]
      _ = ∑ _w : Fin n → Fin L, A.card := by
          rw [sum_comm]
          apply sum_congr rfl
          intro w _
          have hinj : Function.Injective (t w) := fun x y eq => Fin.ext (Nat.add_right_cancel eq)
          have hsub : R.filter (fun m => m ∈ A.image (t w)) = A.image (t w) := by
            ext m
            rw [mem_filter, and_iff_right_iff_imp]
            rintro hm
            obtain ⟨x,_,rfl⟩ := mem_image.mp hm
            unfold R t
            rw [mem_range]
            omega
          simp only [sum_boole, Nat.cast_id, hsub, card_image_of_injective _ hinj]
      _ = _ := by simp
  have havg : ∃ m ∈ R, Fintype.card (Fin n → Fin L) ≤ 2 * H * (F m).card := by
    by_contra! hbad
    have hlt := sum_lt_sum_of_nonempty (show R.Nonempty by
        exact ⟨0, mem_range.mpr (by omega)⟩) hbad
    rw [← mul_sum, hsum, sum_const, smul_eq_mul, show R.card = 2 * b from card_range _] at hlt
    nlinarith [Nat.mul_le_mul_left (Fintype.card (Fin n → Fin L)) hA]
  obtain ⟨m,_,hm⟩ := havg
  have hdens : 1 / (2 * H : ℝ) * Fintype.card (Fin n → Fin L) ≤ ((F m).card : ℝ) := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact_mod_cast hm
  obtain ⟨v, ⟨i,hi⟩, hv⟩ := hn (F m) hdens
  let d := ∑ j, if v j = none then 1 else 0
  have hd : 0 < d := sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,mem_univ _,by simp [hi]⟩
  have hdb : d < b+1 := by
    have hh : d ≤ ∑ _j : Fin n, 1 := sum_le_sum fun j _ => by split <;> omega
    simp at hh
    unfold b
    nlinarith
  let a : Fin L := ⟨0,hL⟩
  let u (k : Fin L) (j : Fin n) := (v j).getD k
  have shift (k : Fin L) : S (u k) = S (u a) + k.val * d := by
    unfold S d
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    cases hj : v j <;> simp [u,hj,a]
  have hit (k : Fin L) : ∃ x ∈ A, x.val + b = m + S (u k) := by
    obtain ⟨x,hx,eq⟩ := mem_image.mp (mem_filter.mp (hv k)).2
    refine ⟨x,hx,?_⟩
    change x.val + (b - S (u k)) = m at eq
    have := hs (u k)
    omega
  obtain ⟨x,_,hx⟩ := hit a
  refine ⟨x,⟨d,hdb⟩,hd,?_⟩
  intro j hj
  obtain ⟨y,hy,h'⟩ := hit ⟨j,hj⟩
  rw [shift] at h'
  refine ⟨y,hy,?_⟩
  dsimp only at h' ⊢
  omega

theorem szemeredi_all : Szemeredi := szemeredi_of_dhj density_hales_jewett

end Weighted

/-!
### Density of a sum-free set meeting every progression of multiples

The proof uses the disjoint translates in the proof of Lemma 4.1 of
S. Eberhard, *Følner sequences and sum-free sets*, Bull. Lond. Math. Soc.
46 (2014). We use a least positive index instead of a finite scale selection.
-/
namespace BLMS
open Finset Filter
open scoped Classical
noncomputable section

private def countTo (A : Set ℕ) (N : ℕ) := (Icc 1 N).filter (fun x => x ∈ A)

private lemma long_progression (hsz : Weighted.Szemeredi) (A : Set ℕ)
    (dense : ∀ N₀ : ℕ, ∃ N ≥ N₀, N < 3*(countTo A N).card)
    (L : ℕ) (hL : 0 < L) :
    ∃ x m : ℕ, 0 < m ∧ ∀ j : ℕ, j < L → x+j*m ∈ A := by
  obtain ⟨b,hb,hp⟩ := hsz L 4 hL (by decide)
  let S (t : ℕ) := univ.filter fun z : Fin b => t+1+z.val ∈ A
  by_cases h : ∃ t, b ≤ 4*(S t).card
  · obtain ⟨t,ht⟩ := h
    obtain ⟨x,d,hd,hx⟩ := hp (S t) ht
    refine ⟨t+1+x.val, d.val, hd, fun j hj => ?_⟩
    obtain ⟨z,hz,hz'⟩ := hx j hj
    have hh := (mem_filter.mp hz).2
    simpa only [hz', add_assoc] using hh
  push Not at h
  have bound (n : ℕ) : 4*(countTo A n).card ≤ n + 4*b := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hc : n ≤ b
      · have := card_le_card (filter_subset (fun x => x ∈ A) (Icc 1 n))
        rw [Nat.card_Icc] at this
        unfold countTo
        omega
      let t := n-b
      have ha := ih t (show t < n by unfold t; omega)
      have hadd : countTo A n ⊆ countTo A t ∪ (S t).image (fun z => t+1+z.val) := by
        intro x hx
        obtain ⟨hxI,hxA⟩ := mem_filter.mp hx
        obtain ⟨hl,hu⟩ := mem_Icc.mp hxI
        apply mem_union.mpr
        by_cases hh : x ≤ t
        · exact Or.inl (mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hh⟩,hxA⟩)
        let z : Fin b := ⟨x-(t+1), by unfold t at hh ⊢; omega⟩
        have ez : t+1+z.val = x := Nat.add_sub_of_le (by omega)
        exact Or.inr (mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,ez.symm ▸ hxA⟩,ez⟩)
      have he : (countTo A n).card ≤ (countTo A t).card + (S t).card :=
        (card_le_card hadd).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
      have hh := h t
      unfold t at *
      omega
  obtain ⟨N,hN,hc⟩ := dense (12*b)
  have := bound N
  omega


private lemma separation {A : Set ℕ} (hsf : ∀ x ∈ A, ∀ y ∈ A, x+y ∉ A)
    (hd : ∀ m : ℕ, 0 < m → ∃ k : ℕ, 0 < k ∧ m*k ∈ A)
    {x m L : ℕ} (hm : 0 < m) (hL : 0 < L) (hp : ∀ j : ℕ, j < L → x+j*m ∈ A) :
    ∃ u ∈ A, ∃ v ∈ A, ∀ a ∈ A, ∀ b : ℕ, b+v = a+u →
      ∀ j : ℕ, 0 < j → j < L → b+j*m ∉ A := by
  let P (k : ℕ) := ∃ u ∈ A, ∃ v ∈ A, u + k*m = x + v
  have hex : ∃ k, P k := by
    obtain ⟨k,_,hk⟩ := hd m hm
    exact ⟨k,x,by simpa using hp 0 hL,m*k,hk,by rw [mul_comm k m]⟩
  let k := Nat.find hex
  obtain ⟨u,hu,v,hv,he⟩ := (show P k from Nat.find_spec hex)
  refine ⟨u,hu,v,hv,fun a ha b heq j hj hL' hbj => ?_⟩
  by_cases h : j < k
  · apply Nat.find_min hex (show k-j < k by omega)
    refine ⟨b+j*m,hbj,a,ha,?_⟩
    have e : (k-j)*m + j*m = k*m := by rw [← add_mul,Nat.sub_add_cancel h.le]
    omega
  · have h' := hp (j-k) (by omega)
    have e : (j-k)*m + k*m = j*m := by rw [← add_mul,Nat.sub_add_cancel (by omega)]
    apply hsf a ha _ h'
    rwa [show a+(x+(j-k)*m) = b+j*m by omega]


private lemma omitted_bound (S : Finset ℕ) {N m L : ℕ} (hS : S ⊆ Icc 1 N)
    (hs : ∀ b ∈ S, ∀ j : ℕ, 0 < j → j < L → b+j*m ∉ S) :
    S.card*L ≤ N + L*m := by
  let f (z : ℕ × ℕ) := z.1+z.2*m
  have aux (b c i j : ℕ) (hb : b ∈ S) (hc : c ∈ S) (hi : i < L)
      (he : b+i*m = c+j*m) : i ≤ j := by
    by_contra! h
    have e : (i-j)*m+j*m = i*m := by rw [← add_mul,Nat.sub_add_cancel h.le]
    exact hs b hb (i-j) (by omega) (by omega) (by rwa [show b+(i-j)*m=c by omega])
  have hinj : Set.InjOn f ↑(S ×ˢ range L) := by
    rintro ⟨b,i⟩ hb ⟨c,j⟩ hc he
    obtain ⟨hb',hi⟩ := mem_product.mp (show (b,i) ∈ S ×ˢ range L from hb)
    obtain ⟨hc',hj⟩ := mem_product.mp (show (c,j) ∈ S ×ˢ range L from hc)
    have e := le_antisymm (aux b c i j hb' hc' (mem_range.mp hi) he)
      (aux c b j i hc' hb' (mem_range.mp hj) he.symm)
    subst j
    exact Prod.ext (Nat.add_right_cancel he) rfl
  have hsub : Set.MapsTo f ↑(S ×ˢ range L) ↑(Icc 1 (N+L*m)) := by
    rintro ⟨b,j⟩ h
    obtain ⟨hb,hj⟩ := mem_product.mp (show (b,j) ∈ S ×ˢ range L from h)
    obtain ⟨hl,hu⟩ := mem_Icc.mp (hS hb)
    exact mem_Icc.mpr ⟨hl.trans (Nat.le_add_right _ _),
      Nat.add_le_add hu (Nat.mul_le_mul_right _ (mem_range.mp hj).le)⟩
  have hbound := card_le_card_of_injOn (s:= S ×ˢ range L) (t:=Icc 1 (N+L*m)) f
    (fun _ hz => hsub hz) hinj
  simpa [Nat.card_Icc] using hbound


private lemma triple_count {A : Set ℕ} (hsf : ∀ x ∈ A, ∀ y ∈ A, x+y ∉ A)
    {u v m L : ℕ} (hu : u ∈ A) (hv : v ∈ A)
    (hsep : ∀ a ∈ A, ∀ b : ℕ, b+v = a+u → ∀ j : ℕ, 0 < j → j < L → b+j*m ∉ A)
    (N : ℕ) :
    3 * (countTo A N).card * L ≤ (N+u+v)*L + (N+L*m) := by
  let S := countTo A N
  let B := S.filter fun b => ∃ j : ℕ, 0 < j ∧ j < L ∧ b+j*m ∈ A
  have hS : S ⊆ Icc 1 N := filter_subset _ _
  have hb : B ⊆ S := filter_subset _ _
  have hA : ∀ b ∈ S, b ∈ A := fun _ hh => (mem_filter.mp hh).2
  have hbound : (S \ B).card*L ≤ N + L*m := by
    refine omitted_bound _ (sdiff_subset.trans hS) ?_
    intro b hmem j hj hL' hx
    exact (mem_sdiff.mp hmem).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hmem).1,j,hj,hL',hA _ (mem_sdiff.mp hx).1⟩)
  let U := S.image (fun s => s+u)
  let V := B.image (fun s => s+v)
  have hsub : S ∪ U ∪ V ⊆ Icc 1 (N+u+v) := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · rcases mem_union.mp h with h | h
      · have := mem_Icc.mp (hS h)
        exact mem_Icc.mpr ⟨by omega,by omega⟩
      · obtain ⟨s,hs,rfl⟩ := mem_image.mp h
        have := mem_Icc.mp (hS hs)
        exact mem_Icc.mpr ⟨by omega,by omega⟩
    · obtain ⟨s,hs,rfl⟩ := mem_image.mp h
      have := mem_Icc.mp (hS (hb hs))
      exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hsu : Disjoint S U := by
    refine disjoint_left.mpr fun z hz h => ?_
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    exact hsf s (hA s hs) u hu (hA _ hz)
  have hsv : Disjoint (S ∪ U) V := by
    refine disjoint_left.mpr fun z hz h => ?_
    obtain ⟨b,hb',rfl⟩ := mem_image.mp h
    rcases mem_union.mp hz with h | h
    · exact hsf b (hA b (hb hb')) v hv (hA _ h)
    · obtain ⟨a,ha,he⟩ := mem_image.mp h
      obtain ⟨j,hj,hj',hh⟩ := (mem_filter.mp hb').2
      exact hsep a (hA _ ha) b he.symm j hj hj' hh
  have cu : U.card = S.card := card_image_of_injective _ (fun _ _ he => Nat.add_right_cancel he)
  have cv : V.card = B.card := card_image_of_injective _ (fun _ _ he => Nat.add_right_cancel he)
  have hs := card_le_card hsub
  rw [card_union_of_disjoint hsv, card_union_of_disjoint hsu, cu, cv, Nat.card_Icc] at hs
  have hsum : 3*S.card ≤ N+u+v+(S \ B).card := by
    rw [card_sdiff_of_subset hb]
    omega
  have hmul := Nat.mul_le_mul_right L hsum
  rw [add_mul] at hmul
  exact hmul.trans (Nat.add_le_add_left hbound _)


/-- Sum-free sets containing a multiple of every positive integer have
upper asymptotic density at most one third. -/
theorem sf_upper (hsz : Weighted.Szemeredi) (A : Set ℕ)
    (hsf : ∀ x ∈ A, ∀ y ∈ A, x+y ∉ A)
    (hd : ∀ m : ℕ, 0 < m → ∃ k : ℕ, 0 < k ∧ m*k ∈ A)
    {α : ℝ} (ha : 1/3 < α) :
    ∀ᶠ N : ℕ in Filter.atTop, (((Finset.Icc 1 N).filter (fun x => x ∈ A)).card : ℝ) ≤ α*N := by
  by_cases dense : ∀ N₀ : ℕ, ∃ N ≥ N₀, N < 3*(countTo A N).card
  · have hg : 0 < 3*α-1 := by linarith
    obtain ⟨L,hL⟩ := exists_nat_gt (2/(3*α-1))
    have hp : 0 < L := by exact_mod_cast (lt_trans (show (0 : ℝ) < 2/(3*α-1) by positivity) hL)
    obtain ⟨x,m,hm,hx⟩ := long_progression hsz A dense L hp
    obtain ⟨u,hu,v,hv,hsep⟩ := separation hsf hd hm hp hx
    filter_upwards [eventually_ge_atTop ((u+v+m)*L)] with N hN
    have h₁ : (u+(v:ℝ)+m)*L ≤ N := by exact_mod_cast hN
    have h₂ : 3*((countTo A N).card:ℝ)*L ≤ (N+(u:ℝ)+v)*L + (N+(L:ℝ)*m) := by
      exact_mod_cast triple_count hsf hu hv hsep N
    have h₃ := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hg).mp hL).le
      (Nat.cast_nonneg (α:=ℝ) N)
    change ((countTo A N).card : ℝ) ≤ α*N
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < L by positivity)
    linarith only [h₁,h₂,h₃]
  · push Not at dense
    obtain ⟨N₀,h₀⟩ := dense
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have h₁ : 3*((countTo A N).card : ℝ) ≤ N := by exact_mod_cast h₀ N hN
    have h₂ := mul_le_mul_of_nonneg_right ha.le (Nat.cast_nonneg (α:=ℝ) N)
    change ((countTo A N).card : ℝ) ≤ α*N
    linarith

end
end BLMS

/-!
# Random sum-free sets

The deterministic upper bound applies to sets meeting every set of positive
multiples. We first remove all other samples. On sufficiently divisible
indices this reduces each marginal probability by arbitrarily little.
-/

open Filter MeasureTheory Finset
open scoped Classical Topology
noncomputable section
namespace BLMS

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem vanishing_events (μ : Measure Ω) [IsProbabilityMeasure μ]
    (V : ℕ → Set Ω) (hV : ∀ n, MeasurableSet (V n))
    (hv : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ V n) :
    Tendsto (fun n => μ.real (V n)) atTop (𝓝 0) := by
  let f (n : ℕ) := (V n).indicator (fun _ => (1:ℝ))
  have ht := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := f) (f := fun _ => (0:ℝ)) (fun _ => (1:ℝ))
    (fun n => (measurable_const.indicator (hV n)).aestronglyMeasurable)
    (integrable_const _) (by
      intro n
      filter_upwards with ω
      simp only [f,Set.indicator_apply]
      split <;> simp) (by
      filter_upwards [hv] with ω hω
      exact tendsto_nhds_of_eventually_eq
        (hω.mono fun n hn => Set.indicator_of_notMem hn _))
  simpa [f, integral_indicator_const _ (hV _)] using ht

/-- An almost sure eventual bound on the number of hits gives the same
upper bound on a common lower bound for the marginal probabilities. -/
private theorem marginal_upper (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : ℕ → Set Ω) (hU : ∀ i : ℕ, 0 < i → MeasurableSet (U i))
    {β α : ℝ} (hα : 0 ≤ α) (hm : ∀ i : ℕ, 0 < i → β ≤ μ.real (U i))
    (hc : ∀ᵐ ω ∂μ, ∀ᶠ N : ℕ in atTop,
      (((Icc 1 N).filter (fun i => ω ∈ U i)).card : ℝ) ≤ α*N) :
    β ≤ α := by
  let g (i : ℕ) := (U i).indicator (fun _ => (1:ℝ))
  let V (N : ℕ) := {ω | α*N < ∑ i ∈ Icc 1 N, g i ω}
  have hV (N : ℕ) : MeasurableSet (V N) :=
    measurableSet_lt measurable_const (Finset.measurable_sum _ (fun i hi =>
      measurable_const.indicator (hU i (mem_Icc.mp hi).1)))
  have hv : ∀ᵐ ω ∂μ, ∀ᶠ N in atTop, ω ∉ V N := by
    filter_upwards [hc] with ω hω
    filter_upwards [hω] with N hN
    simpa only [V,Set.mem_ofPred_eq,g,Set.indicator_apply,Finset.sum_boole,not_lt] using hN
  by_contra! hlt
  obtain ⟨N,hp,hN⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((vanishing_events μ V hV hv).eventually_lt_const (sub_pos.mpr hlt))).exists
  have hg : ∀ i ∈ Icc 1 N, Integrable (g i) μ :=
    fun i hi => (integrable_const _).indicator (hU i (mem_Icc.mp hi).1)
  have hi (i : ℕ) (him : i ∈ Icc 1 N) : β ≤ ∫ ω, g i ω ∂μ := by
    have hp' : 0 < i := (mem_Icc.mp him).1
    unfold g
    rw [integral_indicator_const _ (hU i hp'), smul_eq_mul, mul_one]
    exact hm i hp'
  let b := (V N).indicator (fun _ => (N:ℝ))
  have hb : Integrable b μ := (integrable_const _).indicator (hV N)
  have hlo : (fun ω => ∑ i ∈ Icc 1 N, g i ω) ≤ (fun ω => α*N + b ω) := by
    intro ω
    change (∑ i ∈ Icc 1 N, g i ω) ≤ α*N + b ω
    by_cases h : ω ∈ V N
    · rw [show b ω = N from Set.indicator_of_mem h _]
      simp only [g, Set.indicator_apply, Finset.sum_boole]
      have hcard := Nat.cast_le (α := ℝ) |>.mpr (Finset.card_filter_le
        (Icc 1 N) (fun i => ω ∈ U i))
      rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
      exact hcard.trans (le_add_of_nonneg_left (by positivity))
    · rw [show b ω = 0 from Set.indicator_of_notMem h _, add_zero]
      exact le_of_not_gt h
  have H := integral_mono (integrable_finsetSum _ hg) ((integrable_const (α*N)).add hb) hlo
  change (∫ ω, ∑ i ∈ Icc 1 N, g i ω ∂μ) ≤ ∫ ω, α*N + b ω ∂μ at H
  rw [integral_finsetSum _ hg,integral_add (integrable_const (α*N)) hb,
    integral_const,probReal_univ,one_smul] at H
  have H' := (Finset.sum_le_sum hi).trans H
  unfold b at H'
  rw [integral_indicator_const _ (hV N), smul_eq_mul,Finset.sum_const,
    nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at H'
  nlinarith [mul_lt_mul_of_pos_right hN (show (0:ℝ) < N by positivity)]

/-- The marginal probabilities of a random sum-free set cannot all exceed
one third by a fixed positive amount. -/
theorem sf_random (hsz : Weighted.Szemeredi) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : ℕ → Set Ω)
    (hE : ∀ n : ℕ, 0 < n → MeasurableSet (E n))
    (hsf : ∀ᵐ ω ∂μ, ∀ x : ℕ, 0 < x → ω ∈ E x →
      ∀ y : ℕ, 0 < y → ω ∈ E y → ω ∉ E (x+y))
    (δ : ℝ) (hm : ∀ n : ℕ, 0 < n → δ ≤ μ.real (E n)) :
    δ ≤ 1/3 := by
  by_contra! hδ
  obtain ⟨α,ha,hα⟩ := exists_between hδ
  let T (m : ℕ) := ⋃ j : ℕ, ⋃ (_ : 0 < j), E (m*j)
  let G := ⋂ m : ℕ, ⋂ (_ : 0 < m), T m
  let V (n : ℕ) := T n.factorial \ G
  have hT (m : ℕ) (hm' : 0 < m) : MeasurableSet (T m) :=
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun hj => hE _ (Nat.mul_pos hm' hj)
  have hG : MeasurableSet G :=
    MeasurableSet.iInter fun m => MeasurableSet.iInter (hT m)
  have hV (n : ℕ) : MeasurableSet (V n) := (hT _ (Nat.factorial_pos n)).diff hG
  have hv : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ V n := by
    filter_upwards with ω
    by_cases h : ω ∈ G
    · exact Eventually.of_forall fun _ hh => hh.2 h
    simp only [G, Set.mem_iInter] at h
    push Not at h
    obtain ⟨m,hm',hmω⟩ := h
    filter_upwards [eventually_ge_atTop m] with n hn
    intro hn'
    obtain ⟨j,hj,hjω⟩ := Set.mem_iUnion₂.mp hn'.1
    obtain ⟨z,hz⟩ := Nat.dvd_factorial hm' hn
    have hz' : 0 < z := Nat.pos_of_mul_pos_left (hz ▸ Nat.factorial_pos n : 0 < m*z)
    apply hmω
    exact Set.mem_iUnion₂.mpr ⟨z*j,Nat.mul_pos hz' hj,by rwa [← mul_assoc,← hz]⟩
  obtain ⟨n,hn⟩ := ((vanishing_events μ V hV hv).eventually_lt_const (sub_pos.mpr hα)).exists
  let d := n.factorial
  have hd : 0 < d := Nat.factorial_pos n
  let U (i : ℕ) := E (d*i) ∩ G
  have hU (i : ℕ) (hi : 0 < i) : MeasurableSet (U i) :=
    (hE _ (Nat.mul_pos hd hi)).inter hG
  have hm' (i : ℕ) (hi : 0 < i) : δ - μ.real (V n) ≤ μ.real (U i) := by
    apply sub_le_iff_le_add.mpr
    have hsub : E (d*i) ⊆ U i ∪ V n := by
      intro ω hω
      by_cases h : ω ∈ G
      · exact Or.inl ⟨hω,h⟩
      exact Or.inr ⟨Set.mem_iUnion₂.mpr ⟨i,hi,hω⟩,h⟩
    exact (hm _ (Nat.mul_pos hd hi)).trans
      ((measureReal_mono hsub).trans (measureReal_union_le _ _))
  have hα0 : 0 ≤ α := by linarith
  suffices δ - μ.real (V n) ≤ α by linarith
  apply marginal_upper μ U hU hα0 hm'
  filter_upwards [hsf] with ω hω
  by_cases h : ω ∈ G
  · let A := {i : ℕ | 0 < i ∧ ω ∈ E (d*i)}
    have hs : ∀ x ∈ A, ∀ y ∈ A, x+y ∉ A := by
      rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ ⟨_,hz⟩
      rw [Nat.mul_add] at hz
      exact hω _ (Nat.mul_pos hd hx) hx' _ (Nat.mul_pos hd hy) hy' hz
    have hh (m : ℕ) (hm0 : 0 < m) : ∃ k : ℕ, 0 < k ∧ m*k ∈ A := by
      have ht : ω ∈ T (d*m) := Set.mem_iInter₂.mp h (d*m) (Nat.mul_pos hd hm0)
      obtain ⟨k,hk,hk'⟩ := Set.mem_iUnion₂.mp ht
      exact ⟨k,hk,Nat.mul_pos hm0 hk,by rwa [← mul_assoc]⟩
    filter_upwards [sf_upper hsz A hs hh ha] with N hN
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hN
    intro i hi
    obtain ⟨hi,hi'⟩ := (@Finset.mem_filter ℕ (fun a => ω ∈ U a)
      (fun a => Classical.propDecidable _) _ _).mp hi
    exact (@Finset.mem_filter ℕ (fun a => a ∈ A) (fun a => Classical.propDecidable _) _ _).mpr
      ⟨hi,(mem_Icc.mp hi).1,hi'.1⟩
  · filter_upwards with N
    simp [U,h,mul_nonneg hα0 (Nat.cast_nonneg N)]

end BLMS
end



namespace BLMS
open Filter Finset Topology

namespace Folner

/-- Products in a finite box of exponents. There is no requirement that the
generators should be multiplicatively independent. -/
def box (S : Finset ℕ) (k : ℕ) : Finset ℕ :=
  univ.image (fun f : S → Fin k => ∏ i : S, i.val ^ (f i).val)

lemma box_card (S : Finset ℕ) (k : ℕ) : (box S k).card ≤ k ^ S.card := by
  refine card_image_le.trans ?_
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

lemma box_nonempty (S : Finset ℕ) {k : ℕ} (hk : 1 ≤ k) : (box S k).Nonempty := by
  exact ⟨_,mem_image.mpr ⟨fun _ => ⟨0,hk⟩,mem_univ _,rfl⟩⟩

lemma box_pos {S : Finset ℕ} (hp : ∀ n ∈ S, 0 < n) (k : ℕ) :
    ∀ d ∈ box S k, 0 < d := by
  intro d hd
  obtain ⟨f,_,rfl⟩ := mem_image.mp hd
  exact prod_pos fun i _ => pow_pos (hp i i.property) _

lemma box_mul (S : Finset ℕ) (k : ℕ) :
    ∀ n ∈ S, ∀ d ∈ box S k, d*n ∈ box S (k+1) := by
  intro n hn d hd
  obtain ⟨f,_,rfl⟩ := mem_image.mp hd
  let j : S := ⟨n,hn⟩
  let g : S → Fin (k+1) := fun i =>
    ⟨(f i).val + if i=j then 1 else 0, by have hi := (f i).isLt; split <;> omega⟩
  refine mem_image.mpr ⟨g,mem_univ _,?_⟩
  calc
    _ = ∏ i : S, i.val ^ (f i).val * (if i=j then i.val else 1) := by
      refine prod_congr rfl fun i _ => ?_
      simp only [g, pow_add]
      split <;> simp
    _ = _ := by rw [prod_mul_distrib, prod_ite_eq', ite_eq_left (mem_univ j)]

lemma slow_growth (S : Finset ℕ) (r : ℝ) (hr : 1 < r) :
    ∃ k : ℕ, 1 ≤ k ∧ ((box S (k+1)).card : ℝ) ≤ r * (box S k).card := by
  have hr' : 0 < r := by linarith
  by_contra! h
  have lower : ∀ k : ℕ, 1 ≤ k → r^k ≤ r * (box S k).card := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have h₁ : (1:ℝ) ≤ (box S 1).card := by exact_mod_cast card_pos.mpr (box_nonempty S le_rfl)
      simpa using mul_le_mul_of_nonneg_left h₁ hr'.le
    | succ k hk ih =>
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left (ih.trans (h k hk).le) hr'.le
  have tend := tendsto_pow_const_div_const_pow_of_one_lt S.card hr
  obtain ⟨k,hk,hlt⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (tend.eventually (gt_mem_nhds (show 0 < 1/r by positivity)))).exists
  change (k:ℝ)^S.card / r^k < 1/r at hlt
  rw [div_lt_div_iff₀ (by positivity) hr', one_mul, mul_comm] at hlt
  have upper : ((box S k).card : ℝ) ≤ (k:ℝ)^S.card := by exact_mod_cast box_card S k
  exact hlt.not_ge ((lower k hk).trans (mul_le_mul_of_nonneg_left upper hr'.le))

end Folner

/-- A finite multiplicative Følner pair for any finite set of positive dilations. -/
theorem folner (S : Finset ℕ) (hp : ∀ n ∈ S, 0 < n) (r : ℝ) (hr : 1 < r) :
    ∃ D U : Finset ℕ, D.Nonempty ∧ (∀ d ∈ U, 0 < d) ∧ U.Nonempty ∧
      (U.card : ℝ) ≤ r * D.card ∧ (∀ n ∈ S, ∀ d ∈ D, d*n ∈ U) := by
  obtain ⟨k,hk,h⟩ := Folner.slow_growth S r hr
  exact ⟨Folner.box S k, Folner.box S (k+1), Folner.box_nonempty S hk, Folner.box_pos hp _,
    Folner.box_nonempty S (by omega), h, Folner.box_mul S k⟩

end BLMS

/-!
# Compactness for the finite sum-free bound

For a finite family of positive dilations, choose a pair of sets given
by the multiplicative Følner lemma. A large sum-free subset of the
larger set induces a probability measure by pulling back along a
uniformly chosen dilation from the smaller set.

The space of sum-free subsets is a closed subspace of the binary
product. Its probability measures form a compact space, and coordinate
probabilities are continuous. Thus the finite estimates pass to all
positive coordinates simultaneously.
-/

namespace BLMS
open Filter MeasureTheory Finset Topology
open scoped Classical
noncomputable section

namespace Compact

private def space : Set (ℕ → Bool) :=
  {w | ∀ x y : ℕ, ¬ (w x = true ∧ w y = true ∧ w (x+y) = true)}

private theorem closed : IsClosed space := by
  let C (n : ℕ) : Set (ℕ → Bool) := {w | w n = true}
  have hc (n : ℕ) : IsClopen (C n) :=
    (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply n)
  have eq : space = ⋂ x : ℕ, ⋂ y : ℕ, (C x ∩ (C y ∩ C (x+y)))ᶜ := by
    ext w
    simp only [space, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff,
      Set.mem_inter_iff, C]
  rw [eq]
  exact isClosed_iInter fun x => isClosed_iInter fun y =>
    ((hc x).inter ((hc y).inter (hc (x+y)))).compl.isClosed

local instance : CompactSpace space := isCompact_iff_compactSpace.mp closed.isCompact

private def event (n : ℕ) : Set space := {w | w.val n = true}

private theorem clopen (n : ℕ) : IsClopen (event n) :=
  (isClopen_discrete ({true} : Set Bool)).preimage
    ((continuous_apply n).comp continuous_subtypeVal)

private theorem cont (n : ℕ) :
    Continuous (fun μ : ProbabilityMeasure space => (μ : Measure space).real (event n)) := by
  let f : BoundedContinuousFunction space ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨(event n).indicator 1, (clopen n).continuous_indicator continuous_const⟩
  have hf (μ : ProbabilityMeasure space) :
      (μ : Measure space).real (event n) = ∫ w, f w ∂(μ : Measure space) :=
    (integral_indicator_one (clopen n).isClosed.measurableSet).symm
  simp_rw [hf]
  refine continuous_iff_continuousAt.mpr fun μ => ?_
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (show Tendsto (fun ν : ProbabilityMeasure space => ν) (𝓝 μ) (𝓝 μ) from tendsto_id) f

private def dilate (A : Finset ℕ) (hs : ∀ x ∈ A, ∀ y ∈ A, x+y ∉ A) (d : ℕ) : space :=
  ⟨fun n => decide (d*n ∈ A), by
    intro x y h
    simp only [decide_eq_true_eq, mul_add] at h
    exact hs _ h.1 _ h.2.1 h.2.2⟩

private def sample (D : Finset ℕ) (hD : D.Nonempty) : ProbabilityMeasure ℕ :=
  ⟨Measure.uniformOfFinset D, by
    constructor
    rw [Measure.uniformOfFinset_apply]
    have hn : D.card ≠ 0 := hD.card_pos.ne'
    simp [ENNReal.div_self, hn]⟩

private theorem mass (A D : Finset ℕ) (hD : D.Nonempty)
    (hs : ∀ x ∈ A, ∀ y ∈ A, x+y ∉ A) (n : ℕ) :
    (((sample D hD).map (dilate A hs)) : Measure space).real (event n) =
      ((D.filter (fun d => d*n ∈ A)).card : ℝ) / D.card := by
  rw [measureReal_def, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_of_countable _) (clopen n).isClosed.measurableSet]
  change (Measure.uniformOfFinset D _).toReal = _
  rw [Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]
  simp [event, dilate]


private theorem count {A D U : Finset ℕ} (hD : D.Nonempty) (ha : A ⊆ U)
    {α β : ℝ} (hp : 0 < α) (hs : α * U.card < (A.card : ℝ))
    (hu : (U.card : ℝ) ≤ (1+α-β)*D.card)
    {n : ℕ} (hn : 0 < n) (hin : ∀ d ∈ D, d*n ∈ U) :
    β ≤ ((D.filter (fun d => d*n ∈ A)).card : ℝ) / D.card := by
  let B := D.filter (fun d => d*n ∉ A)
  let f (d : ℕ) := d*n
  have hf (S : Finset ℕ) : (S.image f).card = S.card :=
    card_image_of_injOn (fun _ _ _ _ h => Nat.mul_right_cancel hn h)
  have hd : D.image f ⊆ U := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    exact hin d hd
  have hb : B.image f ⊆ U \ A := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    obtain ⟨hd',hn'⟩ := mem_filter.mp hd
    exact mem_sdiff.mpr ⟨hin d hd', hn'⟩
  have hu' := card_le_card hd
  have hb' := card_le_card hb
  rw [hf] at hu' hb'
  have ht : (D.filter (fun d => d*n ∈ A)).card + B.card = D.card :=
    card_filter_add_card_filter_not (s:=D) (fun d => d*n ∈ A)
  have hw := card_sdiff_add_card_eq_card ha
  have hα := mul_le_mul_of_nonneg_left
    (show (D.card:ℝ) ≤ U.card by exact_mod_cast hu') hp.le
  have hpos : (0:ℝ) < D.card := by exact_mod_cast hD.card_pos
  rw [le_div_iff₀ hpos]
  have hcomb : (D.card : ℝ) + A.card ≤
      ((D.filter (fun d => d*n ∈ A)).card:ℝ) + U.card := by
    exact_mod_cast (show D.card + A.card ≤ (D.filter (fun d => d*n ∈ A)).card + U.card by omega)
  linarith


/-- Failure of the finite bound gives a random sum-free set with all
positive-coordinate probabilities above any strictly smaller bound. -/
private theorem law {α β : ℝ} (hp : 0 < α) (hlt : β < α)
    (bad : ∀ U : Finset ℕ, U.Nonempty → (∀ n ∈ U, 0 < n) →
      ∃ A : Finset ℕ, A ⊆ U ∧ (∀ x ∈ A, ∀ y ∈ A, x+y ∉ A) ∧ α * U.card < (A.card : ℝ)) :
    ∃ μ : ProbabilityMeasure space, ∀ n : ℕ, 0 < n →
      β ≤ (μ : Measure space).real (event n) := by
  let C (n : ℕ) := {μ : ProbabilityMeasure space |
    0 < n → β ≤ (μ : Measure space).real (event n)}
  have hclosed (n : ℕ) : IsClosed (C n) := by
    by_cases hn : 0 < n
    · simpa only [C, hn, true_implies] using isClosed_le (continuous_const (y:=β)) (cont n)
    · simp [C, hn]
  have hfin (S : Finset ℕ) :
      (Set.univ ∩ ⋂ n ∈ S, C n).Nonempty := by
    obtain ⟨D,U,hD,hU,hU',hu,hin⟩ := folner (S.filter (0 < ·))
      (fun _ hn => (mem_filter.mp hn).2) (1+α-β) (by linarith)
    obtain ⟨A,ha,hs,hsize⟩ := bad U hU' hU
    refine ⟨(sample D hD).map (dilate A hs), Set.mem_univ _, ?_⟩
    refine Set.mem_iInter.mpr fun n => Set.mem_iInter.mpr fun hn => ?_
    intro hn'
    rw [mass]
    exact count hD ha hp hsize hu hn' (hin n (mem_filter.mpr ⟨hn,hn'⟩))
  obtain ⟨μ,_,hμ⟩ := isCompact_univ.inter_iInter_nonempty C hclosed hfin
  exact ⟨μ,fun n => Set.mem_iInter.mp hμ n⟩

end Compact

/-- The Eberhard–Green–Manners finite sum-free theorem from the
corresponding bound for random sum-free sets. -/
theorem egm (hsz : Weighted.Szemeredi) : EGM := by
  intro α hα
  by_contra! hbad
  obtain ⟨β,hβ,hlt⟩ := exists_between hα
  obtain ⟨μ,hm⟩ := Compact.law (by linarith : 0 < α) hlt hbad
  apply hβ.not_ge
  refine sf_random hsz (μ : Measure Compact.space) Compact.event
    (fun n _ => (Compact.clopen n).isClosed.measurableSet) ?_ β hm
  filter_upwards with w
  intro x _ hx y _ hy hxy
  exact w.property x y ⟨hx,hy,hxy⟩

end
end BLMS


namespace BLMS
open MeasureTheory Finset Filter
noncomputable section
lemma primitive_pos {H N : ℕ} {z : ℕ × ℕ} (hz : z ∈ primitive H N) :
    0 < z.1 ∧ 0 < z.2 := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1
  exact ⟨(mem_Icc.mp h₁).1, (mem_Icc.mp h₂).1⟩

lemma primitive_size (H N : ℕ) : (primitive H N).card ≤ H * N := by
  unfold primitive pairs
  exact (card_filter_le _ _).trans ((card_filter_le _ _).trans (by simp [Nat.card_Icc]))

/-- Applying the gcd reduction to the probability of a Schur triple. The value
zero on the axes only extends the weight to all pairs of natural numbers. -/
lemma primitive_transfer (c : ℝ) (hc : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (E : ℕ → Set Ω), (∀ k, 0 < k → MeasurableSet (E k)) →
      Rect.Invar μ E → ∀ H N : ℕ,
      c*H*N ≤ ∑ z ∈ pairs H N, μ.real ((E z.1 ∩ E z.2) ∩ E (z.1+z.2)) →
      c'*H*N ≤ ∑ z ∈ primitive H N, μ.real ((E z.1 ∩ E z.2) ∩ E (z.1+z.2)) := by
  obtain ⟨c',hc',h⟩ := coprime_reduction c hc
  refine ⟨c',hc',?_⟩
  intro Ω _ μ _ E hE hinv H N hN
  let p (a b : ℕ) := if 0 < a ∧ 0 < b then μ.real ((E a ∩ E b) ∩ E (a+b)) else 0
  have hn : ∀ a b, 0 ≤ p a b := by
    intro a b
    unfold p
    split
    · exact measureReal_nonneg
    · exact le_rfl
  have hu : ∀ a b, p a b ≤ 1 := by
    intro a b
    unfold p
    split
    · exact measureReal_le_one
    · exact zero_le_one
  have hd : ∀ u a b : ℕ, 0 < u → p (u*a) (u*b) = p a b := by
    intro u a b hu'
    by_cases ha : 0 < a
    · by_cases hb : 0 < b
      · obtain ⟨T,hT,ht⟩ := hinv u hu'
        have hs : 0 < a+b := by omega
        have e := hT.measureReal_preimage
          (((hE a ha).inter (hE b hb)).inter (hE _ hs)).nullMeasurableSet
        rw [Set.preimage_inter,Set.preimage_inter,ht a ha,ht b hb,ht _ hs,mul_add] at e
        simpa only [p,ite_eq_left (And.intro ha hb),
          ite_eq_left (And.intro (Nat.mul_pos hu' ha) (Nat.mul_pos hu' hb))] using e
      · simp [p,show b=0 by omega]
    · simp [p,show a=0 by omega]
  have eq : ∀ S : Finset (ℕ × ℕ), S ⊆ pairs H N →
      (∑ z ∈ S, p z.1 z.2) = ∑ z ∈ S, μ.real ((E z.1 ∩ E z.2) ∩ E (z.1+z.2)) := by
    intro S hS
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp (hS hz)).1
    exact ite_eq_left ⟨(mem_Icc.mp h₁).1, (mem_Icc.mp h₂).1⟩
  rw [← eq (primitive H N) (filter_subset _ _)]
  exact h p hn hu hd H N (by rw [eq _ (Subset.refl _)]; exact hN)

/-- Positive density of coprime pairs in all sufficiently large rectangles. -/
theorem primitive_rect_average {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E : ℕ → Set Ω) (hE : ∀ n : ℕ, 0 < n → MeasurableSet (E n))
    (δ : ℝ) (hδ : 1/3 < δ) (hm : ∀ n : ℕ, 0 < n → μ.real (E n) = δ)
    (hinv : Rect.Invar μ E) (hegm : EGM) :
    ∃ c : ℝ, 0 < c ∧ ∃ H₀ : ℕ, ∀ H N : ℕ, H₀ ≤ H → H ≤ N →
      c*H*N ≤ ∑ z ∈ primitive H N, μ.real ((E z.1 ∩ E z.2) ∩ E (z.1+z.2)) := by
  obtain ⟨c,hc,H₀,h⟩ := rect_average μ E hE δ hδ hm
    (fun a b => μ.real ((E a ∩ E b) ∩ E (a+b))) (fun _ _ _ _ => rfl) hinv hegm
  obtain ⟨c',hc',ht⟩ := primitive_transfer c hc
  exact ⟨c',hc',H₀,fun H N hH hN => ht Ω μ E hE hinv H N (h H N hH hN)⟩

/-- In the square, the constants depend only on the common marginal. -/
theorem primitive_square_uniform (hegm : EGM) {δ : ℝ} (hd : 1/3 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (E : ℕ → Set Ω), (∀ k, 0 < k → MeasurableSet (E k)) →
        (∀ k, 0 < k → μ.real (E k) = δ) → Rect.Invar μ E →
        c*N*N ≤ ∑ z ∈ primitive N N, μ.real ((E z.1 ∩ E z.2) ∩ E (z.1+z.2)) := by
  obtain ⟨c,hc,N₀,h⟩ := square_uniform hegm hd
  obtain ⟨c',hc',ht⟩ := primitive_transfer c hc
  refine ⟨c',hc',N₀,?_⟩
  intro N hN Ω _ μ _ E hE hm hinv
  exact ht Ω μ E hE hinv N N (h N hN Ω μ E hE hm)

theorem egm_unconditional : EGM := egm Weighted.szemeredi_all

end
end BLMS


/-!
# The separated blocks obstruction for weighted sumsets

The modulus in block k is 3k². Deleting k residues on each side of its
middle third ensures that the sum of two allowed residues minus a third
is separated from both 0 and 3k² by a quantity tending to infinity.
-/

namespace BLMS.Endpoint

def blocks (L U : ℕ → ℕ) : Set ℕ :=
  {n | ∃ k : ℕ, 1 ≤ k ∧ L k ≤ n ∧ n < U k ∧
    k*k+k ≤ n % (3*k*k) ∧ n % (3*k*k) < 2*k*k-k}

/-- The left endpoints grow fast enough to make whole periods negligible. -/
def lower (k : ℕ) : ℕ := 2^((k+1)^3+2*k)

/-- The right endpoints are excluded. -/
def upper (k : ℕ) : ℕ := lower k * 2^(3*(k+1)^2)

theorem lower_pos (k : ℕ) : 0 < lower k := Nat.pow_pos (by decide)

theorem lower_succ (k : ℕ) : lower (k+1) = upper k * 2^(3*k+6) := by
  unfold upper lower
  rw [← pow_add, ← pow_add]
  congr 1
  ring

theorem lower_mono : Monotone lower := by
  intro i j hij
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  exact Nat.add_le_add (Nat.pow_le_pow_left (Nat.add_le_add_right hij 1) 3)
    (Nat.mul_le_mul_left 2 hij)

theorem lower_bound {k : ℕ} (hk : 1 ≤ k) : (3*k*k)^2 ≤ lower k := by
  have h : k ≤ 2^k := Nat.lt_two_pow_self.le
  have h1 : 2*k + 4 ≤ (k+1)^3 := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
    nlinarith [Nat.zero_le (l^3)]
  calc
    _ ≤ (2^2 * 2^k * 2^k)^2 := Nat.pow_le_pow_left
      (Nat.mul_le_mul (Nat.mul_le_mul (by decide : 3 ≤ 2^2) h) h) 2
    _ = 2^((2+k+k)*2) := by rw [← pow_add, ← pow_add, ← pow_mul]
    _ ≤ lower k := Nat.pow_le_pow_right (by decide) (by omega)

theorem upper_bound {k : ℕ} (hk : 1 ≤ k) : lower k * (k+1) ≤ upper k := by
  have h : k+1 ≤ 3*(k+1)^2 := by nlinarith
  exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) h))

theorem gap_four {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : 4 * upper i ≤ lower j := by
  apply le_trans _ (lower_mono (show i+1 ≤ j by omega))
  rw [lower_succ, Nat.mul_comm 4]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 2 ≤ 3*i+6))

theorem gap_limit {k : ℕ} (hk : 1 ≤ k) : lower (k+1) ≤ upper k * 2^(10*k) := by
  rw [lower_succ]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem gap (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) : i * upper i ≤ lower j := by
  apply le_trans _ (lower_mono (show i+1 ≤ j by omega))
  rw [lower_succ, Nat.mul_comm i]
  exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by omega)))

/-- If x+y=w+d with d fixed, the three residues cannot all lie in the
interior of the middle third once k exceeds d. -/
private theorem residues {x y w d k : ℕ} (h : x+y = w+d) (hd : d < k)
    (hx : k*k+k ≤ x % (3*k*k)) (hx' : x % (3*k*k) < 2*k*k-k)
    (hy : k*k+k ≤ y % (3*k*k)) (hy' : y % (3*k*k) < 2*k*k-k)
    (hw : k*k+k ≤ w % (3*k*k)) (hw' : w % (3*k*k) < 2*k*k-k) : False := by
  let m := 3*k*k
  have h2 : 2*k*k = 2*(k*k) := by ring
  have h3 : 3*k*k = 3*(k*k) := by ring
  have hmod := congrArg (fun t => t % m) h
  change (x+y)%m = (w+d)%m at hmod
  rw [Nat.add_mod, Nat.add_mod w d, Nat.mod_eq_of_lt (show d < m by unfold m; omega),
      Nat.mod_eq_of_lt (show w % m + d < m by unfold m; omega)] at hmod
  by_cases huv : x % m + y % m < m
  · rw [Nat.mod_eq_of_lt huv] at hmod
    unfold m at *
    omega
  · rw [Nat.mod_eq_sub_mod (le_of_not_gt huv),
        Nat.mod_eq_of_lt (show x % m + y % m - m < m by unfold m; omega)] at hmod
    unfold m at *
    omega

/-- Sufficiently large integers whose ratio is at most C belong to the
same block whenever both occur in the construction. -/
private theorem same_block {L U : ℕ → ℕ}
    (sep : ∀ i j : ℕ, 1 ≤ i → i < j → i * U i ≤ L j)
    {C n i j u v : ℕ} (hn : (Finset.range (C+1)).sup U < n)
    (hu : n ≤ u) (hu' : u ≤ C*n) (hlu : L i ≤ u) (hru : u < U i)
    (hv : n ≤ v) (hv' : v ≤ C*n) (hlv : L j ≤ v) (hrv : v < U j) :
    C < i ∧ i = j := by
  have hi : C < i := by
    by_contra! h
    have hmax : U i ≤ (Finset.range (C+1)).sup U :=
      Finset.le_sup (Finset.mem_range.mpr (by omega))
    omega
  have hj : C < j := by
    by_contra! h
    have hmax : U j ≤ (Finset.range (C+1)).sup U :=
      Finset.le_sup (Finset.mem_range.mpr (by omega))
    omega
  refine ⟨hi, ?_⟩
  rcases lt_trichotomy i j with lt|eq|gt
  · have hvi : v < i * U i := calc
      v ≤ C*n := hv'
      _ ≤ i*n := Nat.mul_le_mul_right _ hi.le
      _ < i * U i := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    exact False.elim (hvi.not_ge ((sep i j (by omega) lt).trans hlv))
  · exact eq
  · have huj : u < j * U j := calc
      u ≤ C*n := hu'
      _ ≤ j*n := Nat.mul_le_mul_right _ hj.le
      _ < j * U j := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    exact False.elim (huj.not_ge ((sep j i (by omega) gt).trans hlu))

/-- The two mixed sums and the diagonal yield a forbidden relation. -/
theorem avoids {L U : ℕ → ℕ} (sep : ∀ i j : ℕ, 1 ≤ i → i < j → i * U i ≤ L j)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (t : ℕ) {B : Set ℕ} (hB : B.Infinite) :
    ¬ ∀ x ∈ B, ∀ y ∈ B, a*x + b*y + t ∈ blocks L U := by
  intro h
  obtain ⟨c,hc⟩ := hB.nonempty
  let d := (a+b)*c+t
  let C := a+b+d+1
  obtain ⟨n,hn,hn'⟩ := hB.exists_gt ((Finset.range (C+1)).sup U)
  obtain ⟨i,_,hui,huu,hu,hu'⟩ := h n hn c hc
  obtain ⟨j,_,hvj,hvv,hv,hv'⟩ := h c hc n hn
  obtain ⟨k,_,hwk,hww,hw,hw'⟩ := h n hn n hn
  have hna := Nat.le_mul_of_pos_left n ha
  have hnb := Nat.le_mul_of_pos_left n hb
  have hd : d ≤ d*n := Nat.le_mul_of_pos_right d (by omega)
  have hC : C*n = a*n + b*n + d*n + n := by unfold C; ring
  have hd' : d = a*c + b*c + t := by unfold d; ring
  obtain ⟨hi,rfl⟩ := same_block sep hn' (by omega : n ≤ a*n + b*c + t)
    (by omega) hui huu (by omega : n ≤ a*c + b*n + t) (by omega) hvj hvv
  obtain ⟨_,rfl⟩ := same_block sep hn' (by omega : n ≤ a*n + b*c + t)
    (by omega) hui huu (by omega : n ≤ a*n + b*n + t) (by omega) hwk hww
  apply residues (d := d) _ _ hu hu' hv hv' hw hw'
  · omega
  · unfold C at hi
    omega

/-- An integer shift can be made nonnegative by removing an initial
segment and translating the two copies of the infinite set together. -/
theorem all_shifts {A : Set ℕ} {a b : ℕ} (ha : 0 < a)
    (hA : ∀ (t : ℕ) {B : Set ℕ}, B.Infinite →
      ¬ ∀ x ∈ B, ∀ y ∈ B, a*x + b*y + t ∈ A)
    (t : ℤ) {B : Set ℕ} (hB : B.Infinite) :
    ¬ ∀ x ∈ B, ∀ y ∈ B, (a:ℤ)*x + (b:ℤ)*y + t ∈ ((↑) : ℕ → ℤ) '' A := by
  intro h
  let N := (-t).toNat
  let S := B \ Set.Iio N
  have dom {x : ℕ} (hx : x ∈ S) : N ≤ x := le_of_not_gt (fun lt => hx.2 lt)
  have hinj : Set.InjOn (fun x => x - N) S := by
    intro x hx y hy hxy
    change x - N = y - N at hxy
    have h1 := dom hx
    have h2 := dom hy
    omega
  have hS : S.Infinite := hB.sdiff (Set.finite_Iio N)
  let v : ℤ := ((a:ℤ)+b)*N + t
  have hv : 0 ≤ v := by
    have hN : -(t:ℤ) ≤ (N:ℤ) := by unfold N; omega
    have hmul := Int.mul_le_mul_of_nonneg_right
      (by omega : (1:ℤ) ≤ (a:ℤ)+b) (by omega : (0:ℤ) ≤ N)
    unfold v
    omega
  apply hA v.toNat (hS.image hinj)
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  obtain ⟨z,hz,he⟩ := h x hx.1 y hy.1
  have hzt : a*(x-N) + b*(y-N) + v.toNat = z := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (dom hx),
        Nat.cast_sub (dom hy), Int.toNat_of_nonneg hv, he]
    unfold v
    ring
  change a*(x-N) + b*(y-N) + v.toNat ∈ A
  rwa [hzt]

/-- No translate by an integer works, even when the two coefficients coincide. -/
theorem avoids_int {L U : ℕ → ℕ} (sep : ∀ i j : ℕ, 1 ≤ i → i < j → i * U i ≤ L j)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (t : ℤ) {B : Set ℕ} (hB : B.Infinite) :
    ¬ ∀ x ∈ B, ∀ y ∈ B, (a:ℤ)*x + (b:ℤ)*y + t ∈ ((↑) : ℕ → ℤ) '' blocks L U :=
  all_shifts ha (fun v _ hC => avoids sep ha hb v hC) t hB

/-- Explicit counterexample family with its interval endpoints fixed. -/
theorem explicit_avoids {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (t : ℤ)
    {B : Set ℕ} (hB : B.Infinite) :
    ¬ ∀ x ∈ B, ∀ y ∈ B, (a:ℤ)*x + (b:ℤ)*y + t ∈ ((↑) : ℕ → ℤ) '' blocks lower upper :=
  avoids_int gap ha hb t hB

end BLMS.Endpoint



open scoped Classical
open Finset Filter Topology
noncomputable section
namespace BLMS.Endpoint
set_option maxHeartbeats 1000000

variable {L U : ℕ → ℕ}

def blockMass (A : Set ℕ) (l u : ℕ) : ℝ :=
  ∑ n ∈ Icc l u, if n ∈ A then (n:ℝ)⁻¹ else 0

def windows (A : Set ℕ) (R : ℕ) : ℝ :=
  ⨆ M : ℕ, blockMass A (M+1) ((M+1)*R) / Real.log R

private lemma invsum (n : ℕ) :
    ∑ i ∈ Icc 1 n, (i:ℝ)⁻¹ = harmonic n := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  rfl

private lemma harmonic_window {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    ∑ n ∈ Icc a b, (n:ℝ)⁻¹ = (harmonic b : ℝ) - harmonic (a-1) := by
  have hh := sum_Ico_consecutive (fun i => (i:ℝ)⁻¹) (show 1 ≤ a from ha) (show a ≤ b+1 by omega)
  rw [show Ico 1 a = Icc 1 (a-1) by ext i; simp; omega,
      show Ico a (b+1) = Icc a b by ext i; simp,
      show Ico 1 (b+1) = Icc 1 b by ext i; simp,
      invsum, invsum] at hh
  linarith

lemma log_bounds {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log (b : ℝ) - Real.log (a : ℝ) - 1 ≤ ∑ n ∈ Icc a b, (n : ℝ)⁻¹ ∧
    ∑ n ∈ Icc a b, (n : ℝ)⁻¹ ≤ Real.log (b : ℝ) - Real.log (a : ℝ) + 1 := by
  rw [harmonic_window ha hab]
  have hb : 0 < b := by omega
  have h1 := log_add_one_le_harmonic (a-1)
  rw [Nat.sub_add_cancel ha] at h1
  have h2 : Real.log (b:ℝ) ≤ harmonic b :=
    le_trans (Real.log_le_log (by positivity) (by gcongr; omega)) (log_add_one_le_harmonic b)
  have h3 : Real.log ((a-1 : ℕ) : ℝ) ≤ Real.log a := by
    by_cases h : a = 1
    · simp [h]
    apply Real.log_le_log
    · exact_mod_cast (show 0 < a-1 by omega)
    · gcongr; omega
  constructor
  · linarith [harmonic_le_one_add_log (a-1)]
  · linarith [harmonic_le_one_add_log b]

private def blockIndex (L U : ℕ → ℕ) (n : ℕ) : ℕ :=
  if h : n ∈ blocks L U then Classical.choose h else 1

private lemma blockSpec {n : ℕ} (hn : n ∈ blocks L U) :
    let k := blockIndex L U n
    1 ≤ k ∧ L k ≤ n ∧ n < U k ∧ k*k+k ≤ n % (3*k*k) ∧ n % (3*k*k) < 2*k*k-k := by
  simp only [blockIndex, dite_eq_left hn]
  exact Classical.choose_spec hn

private def shell (n k i : ℕ) := n - k*k + i*(k*k)

private lemma shell_bound {n k i : ℕ} (hi : i < 3) (hn : (3*k*k)^2 ≤ n) (hk : 1 ≤ k) :
    n ≤ 2 * shell n k i ∧ shell n k i ≤ 2*n ∧ 0 < shell n k i := by
  have h : 2*(k*k) < n := by nlinarith [show 1 ≤ k*k by nlinarith]
  have hb : i*(k*k) ≤ 2*(k*k) := by gcongr; omega
  unfold shell
  omega

private lemma shell_res {n k i : ℕ} (hi : i < 3)
    (hr : k*k+k ≤ n % (3*k*k)) (ht : n % (3*k*k) < 2*k*k-k) :
    i*(k*k) ≤ shell n k i % (3*k*k) ∧ shell n k i % (3*k*k) < i*(k*k)+k*k := by
  have hdiv := Nat.mod_add_div n (3*k*k)
  have hb : i*(k*k) ≤ 2*(k*k) := by gcongr; omega
  rw [show shell n k i = (n % (3*k*k) - k*k + i*(k*k)) + (3*k*k) * (n/(3*k*k)) by
    unfold shell; omega]
  rw [Nat.add_mul_mod_self_left]
  have hp : 3*k*k = 3*(k*k) := by ring
  have hq : 2*k*k = 2*(k*k) := by ring
  rw [Nat.mod_eq_of_lt (by omega : n % (3*k*k) - k*k + i*(k*k) < 3*k*k)]
  omega


private lemma shell_weight {n k : ℕ} (h : (3*k*k)^2 ≤ n) (hk : 1 ≤ k) :
    3 * (n:ℝ)⁻¹ ≤ ∑ i ∈ range 3, (shell n k i:ℝ)⁻¹ := by
  have hp : k*k < n := by nlinarith [show 1 ≤ k*k by nlinarith]
  have hp' : (k:ℝ)*k < n := by exact_mod_cast hp
  have he : 0 < (n:ℝ) - k*k := sub_pos.mpr hp'
  have hn : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hp'
  have hv : (shell n k 2:ℝ) = (n:ℝ) + k*k := by
    unfold shell; rw [show n - k*k + 2*(k*k) = n + k*k by omega]; push_cast; rfl
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, zero_add, hv,
      show shell n k 1 = n by unfold shell; simp; omega,
      show shell n k 0 = n - k*k by simp [shell], Nat.cast_sub hp.le, Nat.cast_mul]
  have hpp : 0 < (n:ℝ) - (k:ℝ)^2 := by simpa [pow_two] using he
  field_simp
  nlinarith [sq_nonneg ((k : ℝ)*k)]

private def spread (L U : ℕ → ℕ) (z : ℕ × ℕ) : ℕ :=
  shell z.1 (blockIndex L U z.1) z.2

private lemma spread_injective
    (hl : ∀ k, 1 ≤ k → (3*k*k)^2 ≤ L k)
    (hg : ∀ i j, 1 ≤ i → i < j → 4 * U i ≤ L j)
    (X : Finset ℕ) (hx : ∀ n ∈ X, n ∈ blocks L U) :
    Set.InjOn (spread L U) ↑(X ×ˢ range 3) := by
  rintro ⟨n,i⟩ hni ⟨m,j⟩ hmj he
  obtain ⟨hn,hi⟩ := mem_product.mp hni
  obtain ⟨hm,hj⟩ := mem_product.mp hmj
  change i ∈ range 3 at hi
  change j ∈ range 3 at hj
  rw [mem_range] at hi hj
  let k := blockIndex L U n
  let l := blockIndex L U m
  obtain ⟨hk,hal,hau,ha1,ha2⟩ := blockSpec (hx n hn)
  obtain ⟨hl',hbl,hbu,hb1,hb2⟩ := blockSpec (hx m hm)
  obtain ⟨hax,hay,-⟩ := shell_bound hi ((hl _ hk).trans hal) hk
  obtain ⟨hbx,hby,-⟩ := shell_bound hj ((hl _ hl').trans hbl) hl'
  change shell n k i = shell m l j at he
  have e : blockIndex L U n = blockIndex L U m := by
    change k = l
    rcases lt_trichotomy k l with h | h | h
    · have := hg _ _ hk h
      unfold k l at *
      omega
    · exact h
    · have := hg _ _ hl' h
      unfold k l at *
      omega
  unfold k l at he
  rw [← e] at he hb1 hb2
  have ha := shell_res hi ha1 ha2
  have hb := shell_res hj hb1 hb2
  rw [← he] at hb
  have eij : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · have hh := Nat.mul_le_mul_right (blockIndex L U n * blockIndex L U n) h
      rw [Nat.succ_mul] at hh
      omega
    · exact h
    · have hh := Nat.mul_le_mul_right (blockIndex L U n * blockIndex L U n) h
      rw [Nat.succ_mul] at hh
      omega
  subst j
  have f := Nat.mod_le n (3 * blockIndex L U n * blockIndex L U n)
  have g := Nat.mod_le m (3 * blockIndex L U n * blockIndex L U n)
  unfold shell at he
  have : n = m := by omega
  rw [this]


/-- Each admitted integer has three disjoint copies in a slightly larger
window. Convexity of the reciprocal compensates for the two translations. -/
theorem block_upper (hl : ∀ k, 1 ≤ k → (3*k*k)^2 ≤ L k)
    (hg : ∀ i j, 1 ≤ i → i < j → 4 * U i ≤ L j) (M R : ℕ) (hr : 1 ≤ R) :
    3 * blockMass (blocks L U) (M+1) ((M+1)*R) ≤ Real.log R + Real.log 4 + 1 := by
  let X := (Icc (M+1) ((M+1)*R)).filter (· ∈ blocks L U)
  have hx : ∀ n ∈ X, n ∈ blocks L U := fun n h => (mem_filter.mp h).2
  let a := M/2+1
  let b := 2*((M+1)*R)
  have hsub : ((X ×ˢ range 3).image (spread L U)) ⊆ Icc a b := by
    intro z hz
    obtain ⟨⟨n,i⟩,hni,rfl⟩ := mem_image.mp hz
    obtain ⟨hn,hi⟩ := mem_product.mp hni
    obtain ⟨hlow,hhigh⟩ := mem_Icc.mp (mem_filter.mp (show n ∈ X from hn)).1
    obtain ⟨hk,hal,-⟩ := blockSpec (hx n hn)
    obtain ⟨h1,h2,-⟩ := shell_bound (show i < 3 from mem_range.mp hi) ((hl _ hk).trans hal) hk
    change shell n (blockIndex L U n) i ∈ Icc a b
    apply mem_Icc.mpr
    unfold a b; omega
  have ha : 0 < a := by unfold a; omega
  have hab : a ≤ b := by
    have : M+1 ≤ (M+1)*R := Nat.le_mul_of_pos_right _ hr
    unfold a b; omega
  calc
    3 * blockMass (blocks L U) (M+1) ((M+1)*R) = 3 * ∑ n ∈ X, (n:ℝ)⁻¹ := by simp [X,sum_filter,blockMass]
    _ ≤ ∑ z ∈ (X ×ˢ range 3).image (spread L U), (z:ℝ)⁻¹ := by
      rw [sum_image (spread_injective hl hg X hx), sum_product, mul_sum]
      apply sum_le_sum
      intro n hn
      obtain ⟨hk,hal,-⟩ := blockSpec (hx n hn)
      change 3 * (n : ℝ)⁻¹ ≤ ∑ i ∈ range 3, (shell n (blockIndex L U n) i : ℝ)⁻¹
      exact shell_weight (n:=n) (k:=blockIndex L U n) ((hl _ hk).trans hal) hk
    _ ≤ ∑ z ∈ Icc a b, (z:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ ≤ Real.log (b:ℝ) - Real.log a + 1 := (log_bounds ha hab).2
    _ ≤ _ := by
      have hb : 0 < (b:ℝ) := by exact_mod_cast ha.trans_le hab
      have hh : b ≤ 4*a*R := by
        unfold a b; rw [← mul_assoc]; exact Nat.mul_le_mul_right R (by omega)
      have hbb : (b:ℝ) ≤ 4*a*R := by exact_mod_cast hh
      have hv := Real.log_le_log hb hbb
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at hv
      linarith

/-- A full period visits each residue once, independently of the initial shift. -/
theorem residue_count (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    let p := 3*k*k
    ((Finset.range p).filter (fun d => k*k+k ≤ (n+d) % p ∧ (n+d) % p < 2*k*k-k)).card =
      k*k-2*k := by
  intro p
  let f (d : ℕ) := (n+d) % p
  let Q (x : ℕ) := k*k+k ≤ x ∧ x < 2*k*k-k
  have hp : 0 < p := by unfold p; positivity
  have hf : Set.InjOn f ↑(range p) := by
    intro a ha b hb h
    exact (Nat.ModEq.add_left_cancel' n (show n+a ≡ n+b [MOD p] from h)).eq_of_lt_of_lt
      (mem_range.mp ha) (mem_range.mp hb)
  have hall : (range p).image f = range p := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injOn hf).ge
    intro x hx
    obtain ⟨d,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ hp)
  have hfilter : (range p).filter Q = Ico (k*k+k) (2*k*k-k) := by
    ext x
    simp only [mem_filter, mem_range, mem_Ico, Q, p, mul_assoc]
    omega
  change ((range p).filter (fun d => Q (f d))).card = _
  rw [← card_image_of_injOn (hf.mono (show ↑((range p).filter (fun d => Q (f d))) ⊆
    (↑(range p) : Set ℕ) from fun _ hx => (mem_filter.mp hx).1)), ← filter_image (p := Q) (f := f),
    hall, hfilter, Nat.card_Ico, mul_assoc]
  omega



private lemma period_lower {k R : ℕ} (hk : 2 ≤ k) (hl : (3*k*k)^2 ≤ L k)
    (hu : L k * R ≤ U k)
    (hc : ∀ n : ℕ, let p := 3*k*k
      ((range p).filter (fun d => k*k+k ≤ (n+d) % p ∧ (n+d) % p < 2*k*k-k)).card = k*k-2*k) :
    ((k*k-2*k : ℕ) : ℝ) * (∑ y ∈ Icc (2*L k) (L k*R), (y:ℝ)⁻¹) ≤
      ((3*k*k : ℕ) : ℝ) * blockMass (blocks L U) (L k) (L k*R) := by
  let p := 3*k*k
  have hp : 0 < p := by unfold p; positivity
  have hpL : p ≤ L k := (show p ≤ p^2 by nlinarith).trans hl
  let X := Icc (2*L k) (L k*R)
  let W (z : ℕ) := if z ∈ blocks L U then (z:ℝ)⁻¹ else 0
  let f (d y : ℕ) := y-p+d
  have hsubset (d : ℕ) (hd : d ∈ range p) (y : ℕ) (hy : y ∈ X) :
      L k ≤ f d y ∧ f d y ≤ L k * R ∧ f d y ≤ y ∧ f d y < U k := by
    rw [mem_range] at hd
    obtain ⟨h1,h2⟩ := mem_Icc.mp hy
    unfold f; omega
  have hbound (d : ℕ) (hd : d ∈ range p) :
      ∑ y ∈ X, W (f d y) ≤ blockMass (blocks L U) (L k) (L k*R) := by
    have hinj : Set.InjOn (f d) ↑X := by
      intro a ha b hb e
      have h1 : 2*L k ≤ a := (mem_Icc.mp ha).1
      have h2 : 2*L k ≤ b := (mem_Icc.mp hb).1
      unfold f at e; omega
    have hs : X.image (f d) ⊆ Icc (L k) (L k*R) := by
      intro n hn
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hn
      obtain ⟨a,b,-⟩ := hsubset d hd y hy
      exact mem_Icc.mpr ⟨a,b⟩
    rw [← sum_image (f:=W) hinj]
    apply sum_le_sum_of_subset_of_nonneg hs
    intro n _ _
    unfold W; split <;> positivity
  have hcount (y : ℕ) (hy : y ∈ X) :
      ((k*k-2*k : ℕ) : ℝ) * (y:ℝ)⁻¹ ≤ ∑ d ∈ range p, W (f d y) := by
    let S := (range p).filter (fun d => k*k+k ≤ f d y % p ∧ f d y % p < 2*k*k-k)
    have hs : S.card = k*k-2*k := hc (y-p)
    calc
      _ = ∑ _d ∈ S, (y:ℝ)⁻¹ := by rw [sum_const, nsmul_eq_mul, hs]
      _ ≤ ∑ d ∈ S, W (f d y) := by
        apply sum_le_sum
        intro d hd
        obtain ⟨hd',hres⟩ := mem_filter.mp hd
        obtain ⟨a,-,b,c⟩ := hsubset d hd' y hy
        have hmem : f d y ∈ blocks L U := ⟨k, by omega, a, c, hres⟩
        unfold W; rw [ite_eq_left hmem]
        exact inv_anti₀ (by exact_mod_cast (show 0 < f d y by omega)) (by exact_mod_cast b)
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intros; unfold W; split <;> positivity
  rw [mul_sum]
  refine le_trans (sum_le_sum hcount) ?_
  rw [sum_comm]
  apply le_trans (sum_le_sum hbound)
  rw [sum_const, nsmul_eq_mul, card_range]

/-- On a single sufficiently long block, averaging over a period gives
the lower bound with the exact fraction of admissible residues. -/
theorem block_lower {k R : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ R) (hl : (3*k*k)^2 ≤ L k)
    (hu : L k * R ≤ U k) :
    (1/3 - 2/(3*(k:ℝ))) * (Real.log R - Real.log 2 - 1) ≤
      blockMass (blocks L U) (L k) (L k * R) := by
  have hp : 0 < 3*k*k := by positivity
  have ha : 0 < L k := (show 0 < (3*k*k)^2 from pow_pos hp _).trans_le hl
  have hm : 2*L k ≤ L k*R := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hr
  have hlo := (log_bounds (show 0 < 2*L k by positivity) hm).1
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at hlo
  have hp' : (0:ℝ) < ↑(3*k*k : ℕ) := by exact_mod_cast hp
  apply (mul_le_mul_iff_right₀ hp').mp
  rw [← mul_assoc]
  have hf : (↑(3*k*k : ℕ) : ℝ)*(1/3 - 2/(3*(k:ℝ))) = ↑(k*k-2*k : ℕ) := by
    rw [Nat.cast_sub (by nlinarith : 2*k ≤ k*k)]
    push_cast
    have hk' : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
    field_simp
  rw [hf]
  exact (mul_le_mul_of_nonneg_left (by linarith :
    Real.log R - Real.log 2 - 1 ≤ ∑ y ∈ Icc (2*L k) (L k*R), (y:ℝ)⁻¹)
    (by positivity)).trans (period_lower hk hl hu (fun n => residue_count n hk))

/-- The supremum over all multiplicative intervals of ratio R converges
to one third. In particular its limsup and liminf agree. -/
theorem blocks_banach (hl : ∀ k, 1 ≤ k → (3*k*k)^2 ≤ L k)
    (hu : ∀ k, 1 ≤ k → L k*(k+1) ≤ U k)
    (hg : ∀ i j, 1 ≤ i → i < j → 4 * U i ≤ L j) :
    Tendsto (windows (blocks L U)) atTop (𝓝 (1/3 : ℝ)) := by
  let lo (R : ℕ) := (1/3 - 2/(3*(R:ℝ))) * (1 - (Real.log 2 + 1)/Real.log R)
  let hi (R : ℕ) := 1/3 + ((Real.log 4 + 1)/3)/Real.log R
  have hn : Tendsto (fun R : ℕ => (R:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun R : ℕ => Real.log R) atTop atTop := Real.tendsto_log_atTop.comp hn
  have hlo : Tendsto lo atTop (𝓝 (1/3 : ℝ)) := by
    have h1 : Tendsto (fun R : ℕ => 2/(3*(R:ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hn.const_mul_atTop (by norm_num))
    have h2 : Tendsto (fun R : ℕ => (Real.log 2 + 1)/Real.log R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ht
    simpa only [sub_zero, mul_one, lo] using
      ((tendsto_const_nhds (x := (1/3:ℝ))).sub h1).mul ((tendsto_const_nhds (x := (1:ℝ))).sub h2)
  have hhi : Tendsto hi atTop (𝓝 (1/3 : ℝ)) := by
    have h3 : Tendsto (fun R : ℕ => ((Real.log 4 + 1)/3)/Real.log R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ht
    simpa only [add_zero, hi] using (tendsto_const_nhds (x := (1/3:ℝ))).add h3
  have bounds : ∀ᶠ R in atTop, lo R ≤ windows (blocks L U) R ∧ windows (blocks L U) R ≤ hi R := by
    filter_upwards [eventually_ge_atTop 2] with R hr
    have hp : 0 < Real.log R := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
    let w (M : ℕ) := blockMass (blocks L U) (M+1) ((M+1)*R) / Real.log R
    have hw : ∀ M, w M ≤ hi R := by
      intro M
      apply (div_le_iff₀ hp).mpr
      unfold hi
      rw [add_mul _ _ (Real.log R), div_mul_cancel₀ _ hp.ne']
      linarith [block_upper hl hg M R (by omega)]
    refine ⟨?_, ciSup_le hw⟩
    have hb : BddAbove (Set.range w) := ⟨hi R, by rintro _ ⟨M, rfl⟩; exact hw M⟩
    refine le_trans ?_ (le_ciSup hb (L R - 1))
    have hL := hl R (by omega)
    have ha : 1 ≤ L R := (show 0 < (3*R*R)^2 by positivity).trans_le hL
    unfold w lo
    rw [Nat.sub_add_cancel ha, show 1 - (Real.log 2 + 1)/Real.log R =
        (Real.log R - Real.log 2 - 1)/Real.log R by field_simp; ring, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (block_lower hr hr hL
      ((Nat.mul_le_mul_left (L R) (Nat.le_succ R)).trans (hu R (by omega)))) hp.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)

theorem endpoint_banach :
    Tendsto (windows (blocks lower upper)) atTop (𝓝 (1/3 : ℝ)) :=
  blocks_banach (fun _ hk => lower_bound hk) (fun _ hk => upper_bound hk)
    (fun _ _ hi hij => gap_four hi hij)

end BLMS.Endpoint
end



/-!
# Ordinary logarithmic density of the separated block construction

The accumulated deficit through stage k is bounded by a quadratic
polynomial in k, while the logarithm of the endpoint grows cubically.
-/

namespace BLMS.Endpoint

open scoped Classical
open Finset Filter Topology
noncomputable section

private theorem ord_mass_mono {A : Set ℕ} {i j : ℕ} (h : i ≤ j) :
    blockMass A 1 i ≤ blockMass A 1 j := by
  unfold blockMass
  apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h)
  intro x _ _
  split <;> positivity

private theorem ord_add_block (A : Set ℕ) {k : ℕ} (hk : 1 ≤ k) :
    blockMass A 1 (lower k - 1) + blockMass A (lower k) (upper k) ≤
      blockMass A 1 (lower (k+1) - 1) := by
  have hp := lower_pos k
  have hu : lower k ≤ upper k := (Nat.le_mul_of_pos_right _ (by omega : 0 < k+1)).trans
    (upper_bound hk)
  have hg : 4 * upper k ≤ lower (k+1) := gap_four hk (Nat.lt_succ_self k)
  have hd : Disjoint (Icc 1 (lower k - 1)) (Icc (lower k) (upper k)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [mem_Icc] at hx hy
    omega
  unfold blockMass
  rw [← sum_union hd]
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    simp only [mem_Icc, mem_union] at hx ⊢
    omega
  · intro x _ _
    split <;> positivity

private theorem ord_block_estimate {k : ℕ} (hk : 2 ≤ k) :
    ((k:ℝ)+1)^2 * Real.log 2 - 10*((k:ℝ)+1) ≤
      (1/3 - 2/(3*(k:ℝ))) * (Real.log ((↑(2^(3*(k+1)^2):ℕ)):ℝ) - Real.log 2 - 1) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  push_cast
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  field_simp
  nlinarith [mul_nonneg (sq_nonneg ((k:ℝ)+1)) (sub_nonneg.mpr hl),
    mul_nonneg hp.le (sub_nonneg.mpr hl), Real.log_two_gt_d9]

private theorem ord_lower_log (k : ℕ) :
    Real.log (lower k : ℝ) = (((k:ℝ)+1)^3+2*(k:ℝ)) * Real.log 2 := by
  unfold lower
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  push_cast
  rfl

private theorem ord_bracket {K N : ℕ} (hN : lower K ≤ N) :
    ∃ k : ℕ, K ≤ k ∧ lower k ≤ N ∧ N < lower (k+1) := by
  have ex : ∃ k : ℕ, N < lower (k+1) := by
    refine ⟨N, Nat.lt_two_pow_self.trans_le ?_⟩
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    omega
  let k := Nat.find ex
  have hu : N < lower (k+1) := Nat.find_spec ex
  have hlo : K ≤ k := by
    by_contra! hh
    exact hu.not_ge ((lower_mono hh).trans hN)
  refine ⟨k,hlo,?_,hu⟩
  by_cases hk : k = 0
  · exact (lower_mono (show k ≤ K by omega)).trans hN
  · have h := Nat.find_min ex (show k-1 < k by omega)
    change ¬N < lower (k-1+1) at h
    rw [Nat.sub_add_cancel (by omega)] at h
    omega

private theorem ord_log_compare {k N : ℕ} (hk : 2 ≤ k)
    (hlo : lower k ≤ N) (hhi : N < lower (k+1)) :
    (k:ℝ)^3 / 2 ≤ Real.log N ∧
      Real.log N ≤ (k:ℝ)^3 * Real.log 2 + 17*(k:ℝ)^2 := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hN : 0 < N := (lower_pos k).trans_le hlo
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h2 : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  constructor
  · apply le_trans _ (Real.log_le_log (by exact_mod_cast lower_pos k : (0:ℝ) < (lower k:ℝ))
      (by exact_mod_cast hlo))
    rw [ord_lower_log]
    have h0 : (0:ℝ) ≤ k := by positivity
    apply le_trans _ (mul_le_mul_of_nonneg_left h2
      (by positivity : 0 ≤ ((k:ℝ)+1)^3 + 2*(k:ℝ)))
    nlinarith
  · apply le_trans (Real.log_le_log (by exact_mod_cast hN)
      (by exact_mod_cast hhi.le : (N:ℝ) ≤ (lower (k+1):ℝ))) _
    rw [ord_lower_log]
    push_cast
    have hs : 6*(k:ℝ)^2 + 14*(k:ℝ) + 10 ≤ 17*(k:ℝ)^2 := by nlinarith
    have hh := mul_le_mul_of_nonneg_left hl
      (by positivity : (0:ℝ) ≤ 6*(k:ℝ)^2+14*(k:ℝ)+10)
    linarith

private theorem ord_cumulative {k : ℕ} (hk : 2 ≤ k) :
    (k:ℝ)^3 * Real.log 2 / 3 - 10 * (k:ℝ)^2 ≤
      blockMass (blocks lower upper) 1 (lower k-1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h0 : 0 ≤ blockMass (blocks lower upper) 1 (lower 2-1) := by
      exact sum_nonneg (fun _ _ => by split <;> positivity)
    push_cast
    linarith [Real.log_two_lt_d9]
  | succ k hk ih =>
    let R : ℕ := 2^(3*(k+1)^2)
    have hr : 2 ≤ R :=
      Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 1 ≤ 3*(k+1)^2 by nlinarith)
    have hs := block_lower (L:=lower) (U:=upper) hk hr (lower_bound (by omega)) le_rfl
    have ha : ((k:ℝ)+1)^2 * Real.log 2 - 10*((k:ℝ)+1) ≤
        blockMass (blocks lower upper) (lower k) (upper k) :=
      (ord_block_estimate hk).trans hs
    refine le_trans ?_ (ord_add_block _ (show 1 ≤ k by omega))
    push_cast
    have hp := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    linarith [Real.log_two_gt_d9, Nat.cast_nonneg (α:=ℝ) k]

theorem ordinary_lower : ∀ l < (1/3:ℝ), ∀ᶠ N : ℕ in atTop,
    l < blockMass (blocks lower upper) 1 N / Real.log N := by
  intro l hl
  obtain ⟨K,hK⟩ := exists_nat_gt (32 / (1/3-l))
  filter_upwards [eventually_ge_atTop (lower (K+2))] with N hN
  obtain ⟨k,hk0,hlo,hhi⟩ := ord_bracket hN
  have hk : 2 ≤ k := by omega
  obtain ⟨hlog₁,hlog₂⟩ := ord_log_compare hk hlo hhi
  have hcum := (ord_cumulative hk).trans
    (ord_mass_mono (show lower k-1 ≤ N by omega))
  have hd : 0 < 1/3-l := by linarith
  have hh : (32:ℝ)/(1/3-l) < (k:ℝ) :=
    hK.trans_le (by exact_mod_cast (show K ≤ k by omega))
  have hgap := mul_lt_mul_of_pos_right ((div_lt_iff₀ hd).mp hh)
    (by positivity : 0 < (k:ℝ)^2)
  have hgap' := mul_le_mul_of_nonneg_left hlog₁ hd.le
  rw [lt_div_iff₀ (show 0 < Real.log N by linarith [show (0:ℝ)<(k:ℝ)^3 by positivity])]
  linarith [sq_nonneg (k:ℝ)]

/-- The ordinary logarithmic density of the separated blocks is one third. -/
theorem blocks_ordinary :
    Tendsto (fun N : ℕ => blockMass (blocks lower upper) 1 N / Real.log N)
      atTop (𝓝 (1/3:ℝ)) := by
  refine tendsto_order.mpr ⟨ordinary_lower, ?_⟩
  intro l hl
  have he : (0:ℝ) < 3*l-1 := by linarith
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
    ht.eventually (eventually_gt_atTop ((Real.log 4+1)/(3*l-1)))] with N hN hgt
  have hu := block_upper (L:=lower) (U:=upper) (fun _ hk => lower_bound hk)
    (fun _ _ hi hij => gap_four hi hij) 0 N (by omega)
  simp only [zero_add,one_mul] at hu
  have hp := Real.log_pos (by exact_mod_cast (show 1<N by omega) : 1 < (N:ℝ))
  rw [div_lt_iff₀ hp]
  linarith [(div_lt_iff₀ he).mp hgt]


/-- Endpoint assertion of Theorem 1.3. The set consists of positive integers,
and the obstruction allows an arbitrary integral translate. -/
theorem sharp_example :
    ∃ A : Set ℕ, (∀ n ∈ A, 0 < n) ∧
      Tendsto (fun N : ℕ => blockMass A 1 N / Real.log N) atTop (𝓝 (1/3:ℝ)) ∧
      Tendsto (windows A) atTop (𝓝 (1/3:ℝ)) ∧
      ∀ a b : ℕ, 0 < a → 0 < b → ∀ t : ℤ, ∀ B : Set ℕ, B.Infinite →
        ¬ ∀ x ∈ B, ∀ y ∈ B, (a:ℤ)*x + (b:ℤ)*y + t ∈ ((↑) : ℕ → ℤ) '' A := by
  refine ⟨blocks lower upper, ?_, blocks_ordinary, endpoint_banach,
    fun _ _ ha hb t _ hB => explicit_avoids ha hb t hB⟩
  rintro n ⟨k,_,h,_⟩
  exact (lower_pos k).trans_le h

end
end BLMS.Endpoint


/-!
# Harmonic windows and the one-coordinate marginal identity

For a set of Banach logarithmic density δ, one sequence of intervals
attains δ simultaneously after every prescribed dilation and complete
average of shifts. This proves the analytic equality labelled "log" in
the proof of Proposition 2.1 in the manuscript.

The estimate is uniform in the endpoints. Grouping the shifts modulo
w = dv gives complete periods. The differences of the reciprocal
weights telescope, and the changes of endpoints cost a bounded amount.
-/

open Finset Filter Topology
open scoped Classical
noncomputable section
namespace BLMS.Endpoint

private def atm (A : Set ℕ) (n : ℕ) : ℝ := if n ∈ A then (n:ℝ)⁻¹ else 0
private def F (A : Set ℕ) (n : ℕ) : ℝ := ∑ i ∈ range n, atm A i

private lemma Fdiff (A : Set ℕ) {a b C : ℕ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ C*a) :
    0 ≤ F A b - F A a ∧ F A b - F A a ≤ C := by
  unfold F
  rw [← sum_Ico_eq_sub _ hab]
  constructor
  · exact sum_nonneg (fun i _ => by unfold atm; split <;> positivity)
  calc
    _ ≤ ∑ _i ∈ Ico a b, (a:ℝ)⁻¹ := by
      apply sum_le_sum
      intro i hi
      have has : (a:ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
      unfold atm
      split
      · exact inv_anti₀ (by positivity) has
      · positivity
    _ = ↑(b-a) * (a:ℝ)⁻¹ := by simp
    _ ≤ ↑(C*a) * (a:ℝ)⁻¹ := by gcongr; omega
    _ = C := by push_cast; field_simp

private lemma grouped (f : ℕ → ℝ) (a b h : ℕ) {w : ℕ} (hw : 0 < w) (hab : a ≤ b) :
    ∑ l ∈ Ico a b, ∑ j ∈ range w, f (w*(l+h)+j) =
      (∑ i ∈ range (w*(b+h)), f i) - ∑ i ∈ range (w*(a+h)), f i := by
  rw [← sum_Ico_eq_sub _ (show w*(a+h) ≤ w*(b+h) by gcongr), ← sum_product _ _ (fun x => f (w*(x.1+h)+x.2))]
  refine sum_bij (fun x _ => w*(x.1+h)+x.2) ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨l,j⟩ hx
    obtain ⟨hl,hj⟩ := mem_product.mp hx
    obtain ⟨hl1,hl2⟩ := mem_Ico.mp hl
    have hjw : j < w := mem_range.mp hj
    change w*(l+h)+j ∈ Ico _ _
    refine mem_Ico.mpr ⟨le_trans (Nat.mul_le_mul_left w (Nat.add_le_add_right hl1 h)) (Nat.le_add_right _ _), ?_⟩
    calc
      _ < w*(l+h)+w := by omega
      _ = w*(l+h+1) := by ring
      _ ≤ w*(b+h) := by exact Nat.mul_le_mul_left w (by omega)
  · rintro ⟨l,j⟩ hx ⟨l',j'⟩ hx' he
    have hj : j < w := mem_range.mp (mem_product.mp hx).2
    have hj' : j' < w := mem_range.mp (mem_product.mp hx').2
    change w*(l+h)+j = w*(l'+h)+j' at he
    have hh := congrArg (· / w) he
    simp only [Nat.mul_add_div hw, Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hj', add_zero] at hh
    have e : l = l' := by omega
    subst l'
    simp_all only [add_right_inj]
  · intro z hz
    obtain ⟨hz1,hz2⟩ := mem_Ico.mp hz
    have h1 : a+h ≤ z / w := (Nat.le_div_iff_mul_le hw).mpr (by rwa [mul_comm])
    have h2 : z / w < b+h := (Nat.div_lt_iff_lt_mul hw).mpr (by rwa [mul_comm (b+h)])
    refine ⟨(z/w-h,z%w), mem_product.mpr ⟨mem_Ico.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
      mem_range.mpr (Nat.mod_lt z hw)⟩, ?_⟩
    change w*(z/w-h+h)+z%w = z
    rw [Nat.sub_add_cancel (by omega : h ≤ z/w), Nat.div_add_mod]


private def shiftAt (A : Set ℕ) (w l h j : ℕ) : ℝ :=
  if w*(l+h)+j ∈ A then ((w:ℝ)*l)⁻¹ else 0

private lemma weight_gap (A : Set ℕ) {l w : ℕ} (h : ℕ) (hw : 0 < w) (hl : 0 < l) :
    let E := ∑ j ∈ range w, shiftAt A w l h j - ∑ j ∈ range w, atm A (w*(l+h)+j)
    0 ≤ E ∧ E ≤ (l:ℝ)⁻¹ - ((l+(h+1) : ℕ) : ℝ)⁻¹ := by
  let a := ((w:ℝ)*l)⁻¹
  let b := ((w:ℝ)*↑(l+(h+1) : ℕ))⁻¹
  have hper : ∀ j ∈ range w,
      0 ≤ shiftAt A w l h j - atm A (w*(l+h)+j) ∧
      shiftAt A w l h j - atm A (w*(l+h)+j) ≤ a-b := by
    intro j hj
    have hu : w*(l+h)+j ≤ w*(l+(h+1)) := by
      rw [← add_assoc, mul_add w _ 1, mul_one]
      exact Nat.add_le_add_left (mem_range.mp hj).le _
    have hd : w*l ≤ w*(l+h)+j := by rw [mul_add]; omega
    have h1 : ((w*(l+h)+j : ℕ) : ℝ)⁻¹ ≤ a :=
      inv_anti₀ (by positivity) (by exact_mod_cast hd)
    have h2 : b ≤ ((w*(l+h)+j : ℕ) : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast hu)
    change 0 ≤ shiftAt _ _ _ _ _ - _ ∧ _ ≤ _ 
    unfold shiftAt atm
    change 0 ≤ (if _ then a else 0) - _ ∧ _ 
    split <;> constructor <;> linarith
  dsimp only
  rw [← sum_sub_distrib]
  refine ⟨sum_nonneg fun j hj => (hper j hj).1, ?_⟩
  calc
    _ ≤ ∑ _j ∈ range w, (a-b) := sum_le_sum fun j hj => (hper j hj).2
    _ = (l:ℝ)⁻¹ - ((l+(h+1) : ℕ) : ℝ)⁻¹ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      unfold a b
      field_simp

private lemma weight_total (A : Set ℕ) {a b w : ℕ} (h : ℕ)
    (hw : 0 < w) (ha : 0 < a) (hab : a ≤ b) :
    let E := (∑ l ∈ Ico a b, ∑ j ∈ range w, shiftAt A w l h j) -
      (∑ l ∈ Ico a b, ∑ j ∈ range w, atm A (w*(l+h)+j))
    0 ≤ E ∧ E ≤ (h:ℝ)+1 := by
  dsimp only
  rw [← sum_sub_distrib]
  have hl : ∀ l ∈ Ico a b, 0 < l := fun l h => ha.trans_le (mem_Ico.mp h).1
  refine ⟨sum_nonneg fun l h' => (weight_gap A h hw (hl l h')).1, ?_⟩
  let f (i:ℕ) := (i:ℝ)⁻¹
  have g {x y : ℕ} (hxy : x ≤ y) : ∑ i ∈ Ico x y, f i = ∑ i ∈ range y, f i - ∑ i ∈ range x, f i :=
    sum_Ico_eq_sub _ hxy
  calc
    _ ≤ ∑ l ∈ Ico a b, (f l - f (l+(h+1))) :=
      sum_le_sum fun l h' => (weight_gap A h hw (hl l h')).2
    _ = ∑ l ∈ Ico a (a+(h+1)), f l - ∑ l ∈ Ico b (b+(h+1)), f l := by
      rw [sum_sub_distrib, sum_Ico_add' f, g hab, g (Nat.add_le_add_right hab _),
        g (Nat.le_add_right a _), g (Nat.le_add_right b _)]
      ring
    _ ≤ ∑ _l ∈ Ico a (a+(h+1)), (1:ℝ) := by
      refine (sub_le_self _ (sum_nonneg (fun _ _ => by unfold f; positivity))).trans ?_
      apply sum_le_sum
      intro l hl'
      have hla : (1:ℝ) ≤ l := by exact_mod_cast ha.trans_le (mem_Ico.mp hl').1
      exact inv_le_one_of_one_le₀ hla
    _ = _ := by simp


private def start (M v : ℕ) := (M-1)/v+1

private lemma shift_ends {v w : ℕ} (hv : 0 < v) (hw : v ≤ w) {a : ℕ} (ha : 0 < a) (h : ℕ) :
    a ≤ w*(start a v + h) ∧ w*(start a v + h) ≤ (w*(h+1))*a := by
  have hm : a ≤ v*(start a v) := by
    unfold start
    rw [mul_add,mul_one,mul_comm v]
    have ht : a-1 < (a-1)/v*v+v := Nat.lt_div_mul_add hv
    omega
  have hn : start a v ≤ a := by
    unfold start
    have := Nat.div_le_self (a-1) v
    omega
  constructor
  · exact hm.trans (Nat.mul_le_mul hw (Nat.le_add_right _ _))
  · rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by nlinarith)

private lemma shift_compare (A : Set ℕ) {M N v w : ℕ} (h : ℕ)
    (hv : 0 < v) (hw : v ≤ w) (hM : 0 < M) (hMN : M ≤ N) :
    |(∑ l ∈ Ico (start M v) (start (N+1) v), ∑ j ∈ range w, shiftAt A w l h j) -
      blockMass A M N| ≤ ↑(w*(h+1)) + (h:ℝ) + 1 := by
  have ha : 0 < start M v := Nat.succ_pos _
  have hab : start M v ≤ start (N+1) v := by
    unfold start; gcongr; omega
  have hh := weight_total A h (hv.trans_le hw) ha hab
  dsimp only at hh
  rw [grouped (atm A) _ _ _ (hv.trans_le hw) hab] at hh
  change 0 ≤ _ - (F A _ - F A _) ∧ _ - (F A _ - F A _) ≤ _ at hh
  have h1 := Fdiff A hM (shift_ends hv hw hM h).1 (shift_ends hv hw hM h).2
  have h2 := Fdiff A (Nat.succ_pos N) (shift_ends hv hw (Nat.succ_pos N) h).1
    (shift_ends hv hw (Nat.succ_pos N) h).2
  have h3 : blockMass A M N = F A (N+1) - F A M := by
    unfold F blockMass
    rw [← sum_Ico_eq_sub _ (by omega : M ≤ N+1),
      show Ico M (N+1) = Icc M N by ext i; simp]
    rfl
  rw [h3]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Average over all shifts 0 ≤ t < wH, with t grouped as wh+j. -/
def shiftMass (A : Set ℕ) (v w H M N : ℕ) : ℝ :=
  (∑ h ∈ range H, ∑ l ∈ Ico (start M v) (start (N+1) v), ∑ j ∈ range w,
    shiftAt A w l h j) / H

theorem shift_bound (A : Set ℕ) {M N v w H : ℕ}
    (hv : 0 < v) (hw : v ≤ w) (hH : 0 < H) (hM : 0 < M) (hMN : M ≤ N) :
    |shiftMass A v w H M N - blockMass A M N| ≤ ↑(w*H) + (H:ℝ) := by
  let g h := (∑ l ∈ Ico (start M v) (start (N+1) v), ∑ j ∈ range w, shiftAt A w l h j)
  have h1 : (0:ℝ) < H := by exact_mod_cast hH
  unfold shiftMass
  rw [div_sub' h1.ne', abs_div,abs_of_pos h1,div_le_iff₀ h1]
  have hh : (H:ℝ) * blockMass A M N = ∑ _h ∈ range H, blockMass A M N := by simp
  rw [hh,← sum_sub_distrib]
  calc
    _ ≤ ∑ h ∈ range H, |g h - blockMass A M N| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _h ∈ range H, (↑(w*H) + (H:ℝ)) := by
      apply sum_le_sum
      intro h he
      have hh' : h+1 ≤ H := mem_range.mp he
      refine (shift_compare A h hv hw hM hMN).trans ?_
      rw [add_assoc]
      gcongr
      exact_mod_cast hh'
    _ = _ := by simp [mul_comm,mul_add]


private lemma whole_bounds {M R : ℕ} (hM : 0 < M) (hR : 1 ≤ R) :
    |blockMass Set.univ M (M*R) - Real.log R| ≤ 1 := by
  have h := log_bounds hM (Nat.le_mul_of_pos_right M hR)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at h
  simp only [blockMass,Set.mem_univ,ite_true]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private lemma weight_le (A : Set ℕ) {M R : ℕ} (hM : 0 < M) (hR : 1 < R) :
    blockMass A M (M*R) / Real.log R ≤ (Real.log R+1) / Real.log R := by
  have hp : 0 < Real.log R := Real.log_pos (by exact_mod_cast hR)
  apply div_le_div_of_nonneg_right _ hp.le
  refine le_trans (b := blockMass Set.univ M (M*R)) ?_ ?_
  · apply sum_le_sum
    intro i _
    simp only [Set.mem_univ,ite_true]
    split <;> simp
  · linarith [(abs_le.mp (whole_bounds hM hR.le)).2]

private lemma attain {A : Set ℕ} {δ : ℝ} (hδ : Tendsto (windows A) atTop (𝓝 δ)) :
    ∃ M : ℕ → ℕ, (∀ R, 0 < M R) ∧
      Tendsto (fun R => blockMass A (M R) (M R * R) / Real.log R) atTop (𝓝 δ) := by
  have pick : ∀ R : ℕ, ∃ m : ℕ, windows A R - (1:ℝ)/(R+1) <
      blockMass A (m+1) ((m+1)*R) / Real.log R :=
    fun R => exists_lt_of_lt_ciSup (show windows A R - (1:ℝ)/(R+1) < windows A R by
      exact sub_lt_self _ (by positivity))
  choose m hm using pick
  refine ⟨fun R => m R+1, fun _ => Nat.succ_pos _, ?_⟩
  have hh : Tendsto (fun R : ℕ => (1:ℝ)/(R+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have h1 := hδ.sub hh
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 hδ
    (Eventually.of_forall fun R => (hm R).le) ?_
  filter_upwards [eventually_ge_atTop 2] with R hR
  have hb : BddAbove (Set.range (fun m : ℕ => blockMass A (m+1) ((m+1)*R) / Real.log R)) :=
    ⟨(Real.log R+1)/Real.log R, by
      rintro _ ⟨n,rfl⟩
      exact weight_le A (Nat.succ_pos n) hR⟩
  exact le_ciSup hb (m R)

private lemma bounded_error {f g : ℕ → ℝ} {δ C : ℝ}
    (hf : Tendsto (fun R : ℕ => f R / Real.log R) atTop (𝓝 δ))
    (h : ∀ R : ℕ, 1 < R → |g R - f R| ≤ C) :
    Tendsto (fun R : ℕ => g R / Real.log R) atTop (𝓝 δ) := by
  have ht : Tendsto (fun R : ℕ => Real.log R) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hC : Tendsto (fun R : ℕ => C / Real.log R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have he : Tendsto (fun R : ℕ => g R / Real.log R - f R / Real.log R) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 2] with R hr
    have hp : 0 < Real.log R := Real.log_pos (by exact_mod_cast (show 1 < R from hr))
    rw [Real.norm_eq_abs,sub_zero,div_sub_div_same,abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right (h R hr) hp.le
  simpa only [sub_add_cancel, zero_add] using he.add hf

/-- One sequence of intervals attains the density after averaging over
any fixed number of full residue classes of shifts. -/
theorem shifted_marginals {A : Set ℕ} {δ : ℝ} (hδ : Tendsto (windows A) atTop (𝓝 δ)) :
    ∃ M : ℕ → ℕ, (∀ R, 0 < M R) ∧
      ∀ v w H : ℕ, 0 < v → v ≤ w → 0 < H →
        Tendsto (fun R => shiftMass A v w H (M R) (M R*R) /
          blockMass Set.univ (M R) (M R*R)) atTop (𝓝 δ) := by
  obtain ⟨M,hM,hm⟩ := attain hδ
  refine ⟨M,hM,?_⟩
  intro v w H hv hw hH
  have h1 : Tendsto (fun R : ℕ => Real.log R / Real.log R) atTop (𝓝 (1:ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with R hR
    exact (div_self (Real.log_pos (x := R) (by exact_mod_cast (show 1 < R from hR))).ne').symm
  have h2 := bounded_error h1 (g := fun R => blockMass Set.univ (M R) (M R*R))
    (fun R hr => whole_bounds (hM R) hr.le)
  have h3 := bounded_error hm (g := fun R => shiftMass A v w H (M R) (M R*R))
    (fun R hr => shift_bound A hv hw hH (hM R) (Nat.le_mul_of_pos_right _ hr.le))
  have h4 := h3.div h2 one_ne_zero
  rw [div_one] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with R hR
  exact div_div_div_cancel_right₀ (Real.log_pos (x := R) (by exact_mod_cast (show 1 < R from hR))).ne' _ _


/-- For fixed v and d, put w = dv. The interval of summation consists of
the integers l such that M ≤ vl ≤ N. -/
def marginalMass (A : Set ℕ) (v w Q M N : ℕ) : ℝ :=
  (∑ l ∈ Ico ((M-1)/v+1) (N/v+1), ∑ t ∈ range Q,
    if w*l+t ∈ A then (l:ℝ)⁻¹ else 0) / Q

lemma marginalMass_eq (A : Set ℕ) (M N v H : ℕ) {w : ℕ} (hw : 0 < w) :
    marginalMass A v w (w*H) M N = shiftMass A v w H M N := by
  let f (l t : ℕ) : ℝ := if w*l+t ∈ A then (l:ℝ)⁻¹ else 0
  have hn (l : ℕ) :
      (∑ t ∈ range (w*H), f l t) / (w:ℝ) =
        ∑ h ∈ range H, ∑ j ∈ range w, shiftAt A w l h j := by
    have hh := grouped (f l) 0 H 0 hw (Nat.zero_le _)
    simp only [add_zero, mul_zero,range_zero,sum_empty,sub_zero,Nat.Ico_zero_eq_range] at hh
    rw [← hh, sum_div]
    apply sum_congr rfl
    intro h _
    rw [sum_div]
    apply sum_congr rfl
    intro j _
    unfold f shiftAt
    rw [mul_add w l h, add_assoc]
    split
    · rw [mul_inv_rev, div_eq_mul_inv]
    · simp
  unfold marginalMass shiftMass start
  rw [sum_comm (s := range H), Nat.cast_mul, div_mul_eq_div_div, sum_div]
  simp only [Nat.add_one_sub_one]
  exact congrArg (· / (H:ℝ)) (sum_congr rfl (fun l _ => hn l))

/-- The logarithmic average in the one-coordinate identity of the
correspondence argument. The same sequence works for every admissible
choice of v, d and Q. -/
theorem marginal_limit {A : Set ℕ} {δ : ℝ} (hδ : Tendsto (windows A) atTop (𝓝 δ)) :
    ∃ M : ℕ → ℕ, (∀ R, 0 < M R) ∧
      ∀ v d Q : ℕ, 0 < v → 0 < d → 0 < Q → d*v ∣ Q →
        Tendsto (fun R => marginalMass A v (d*v) Q (M R) (M R*R) /
          blockMass Set.univ (M R) (M R*R)) atTop (𝓝 δ) := by
  obtain ⟨M,hM,h⟩ := shifted_marginals hδ
  refine ⟨M,hM,?_⟩
  rintro v d Q hv hd hQ ⟨H,rfl⟩
  have hH : 0 < H := Nat.pos_of_mul_pos_left hQ
  simp only [marginalMass_eq A _ _ _ _ (Nat.mul_pos hd hv)]
  exact h v (d*v) H hv (Nat.le_mul_of_pos_left _ hd) hH


end BLMS.Endpoint
end


/-!
# Invariant probability on the positive orbit limit set

This is the weak-limit step in the density case of Proposition 2.1.
Normalized harmonic sums of point masses have invariant accumulation
points. On such a limit, the clopen events detecting divisibility by v
and membership of dn+t in A have the required average over shifts.
-/

open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal
noncomputable section
namespace BLMS.Endpoint
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [SecondCountableTopology X] [TopologicalSpace.MetrizableSpace X]

private lemma sumpos {M N : ℕ} (hM : 0 < M) (hmn : M ≤ N) :
    0 < blockMass Set.univ M N := by
  simp only [blockMass,Set.mem_univ,ite_true]
  exact sum_pos' (fun _ _ => by positivity)
    ⟨M, mem_Icc.mpr ⟨le_rfl,hmn⟩, by positivity⟩

private def empirical (x : ℕ → X) {M N : ℕ} (hM : 0 < M) (hmn : M ≤ N) :
    ProbabilityMeasure X :=
  ⟨∑ n ∈ Icc M N, ENNReal.ofReal ((n:ℝ)⁻¹ / blockMass Set.univ M N) • Measure.dirac (x n), by
    have hs := sumpos hM hmn
    constructor
    rw [sum_apply]
    simp only [smul_apply,smul_eq_mul,measure_univ,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (by intros; positivity), ← sum_div]
    have he : ∑ n ∈ Icc M N, (n:ℝ)⁻¹ = blockMass Set.univ M N := by simp [blockMass]
    rw [he, div_self hs.ne', ENNReal.ofReal_one]⟩

omit [CompactSpace X] in
private lemma empirical_int (x : ℕ → X) {M N : ℕ} (hM : 0 < M) (hmn : M ≤ N)
    (f : X → ℝ) :
    (∫ z, f z ∂(empirical x hM hmn : Measure X)) =
      (∑ n ∈ Icc M N, f (x n) * (n:ℝ)⁻¹) / blockMass Set.univ M N := by
  have hs := sumpos hM hmn
  change (∫ z, f z ∂(∑ n ∈ Icc M N,
    ENNReal.ofReal ((n:ℝ)⁻¹ / blockMass Set.univ M N) • Measure.dirac (x n))) = _
  rw [integral_finsetSum_measure, sum_div]
  · apply sum_congr rfl
    intro i hi
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
    ring
  · intro i hi
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top


private lemma shift_diff {M N : ℕ} (hM : 0 < M) (hmn : M ≤ N)
    (f : ℕ → ℝ) {B : ℝ} (hB : ∀ n, |f n| ≤ B) :
    |(∑ n ∈ Icc M N, f (n+1) * (n:ℝ)⁻¹) - (∑ n ∈ Icc M N, f n * (n:ℝ)⁻¹)| ≤ 2*B := by
  let w := fun n : ℕ => (n:ℝ)⁻¹
  have hw (n : ℕ) : 0 ≤ w n := by unfold w; positivity
  have hi (n : ℕ) : |f n * w n| ≤ B * w n := by
    rw [abs_mul,abs_of_nonneg (hw n)]
    exact mul_le_mul_of_nonneg_right (hB n) (hw n)
  have ha := sum_Icc_sub hmn (fun n => f n * w n)
  rw [sum_sub_distrib] at ha
  have hb : (∑ n ∈ Icc M N, (w n - w (n+1))) = w M - w (N+1) := by
    have hh := sum_Icc_sub hmn w
    rw [sum_sub_distrib] at hh ⊢
    linarith
  refine (abs_sub_le _ (∑ n ∈ Icc M N, f (n+1) * w (n+1)) _).trans ?_
  change |_ - _| + |(∑ n ∈ Icc M N, f (n+1) * w (n+1)) - (∑ n ∈ Icc M N, f n * w n)| ≤ _
  rw [ha, ← sum_sub_distrib]
  have he : |∑ n ∈ Icc M N, (f (n+1) * w n - f (n+1) * w (n+1))| ≤ B*(w M - w (N+1)) := by
    rw [← hb, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hM.trans_le (mem_Icc.mp hn).1
    have hc : 0 ≤ w n - w (n+1) := sub_nonneg.mpr (inv_anti₀ hn' (by simp))
    rw [← mul_sub, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_right (hB _) hc
  refine (add_le_add he ((abs_sub _ _).trans (add_le_add (hi (N+1)) (hi M)))).trans ?_
  have hm : w M ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ M from hM))
  have hB' : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  nlinarith


omit [CompactSpace X] in
private lemma invariant {M N : ℕ → ℕ} {x : ℕ → X} {T : X → X}
    (ht : Continuous T) (hx : ∀ n, T (x n) = x (n+1))
    (hM : ∀ i, 0 < M i) (hmn : ∀ i, M i ≤ N i)
    (hdiv : Tendsto (fun i => blockMass Set.univ (M i) (N i)) atTop atTop)
    {μ : ProbabilityMeasure X}
    (hc : Tendsto (fun i => empirical x (hM i) (hmn i)) atTop (𝓝 μ)) :
    MeasurePreserving T (μ : Measure X) μ := by
  let ν (i : ℕ) := empirical x (hM i) (hmn i)
  have h1 : Tendsto (fun i => (ν i).map T) atTop (𝓝 (μ.map T)) :=
    ((ProbabilityMeasure.continuous_map ht).tendsto μ).comp hc
  have h2 : Tendsto (fun i => (ν i).map T) atTop (𝓝 μ) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_
    intro f
    have hf := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hc f
    have hdiff : Tendsto (fun i => (∫ z, f z ∂((ν i).map T : Measure X)) -
        ∫ z, f z ∂(ν i : Measure X)) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hlim : Tendsto (fun i => 2*‖f‖ / blockMass Set.univ (M i) (N i)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hdiv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ => norm_nonneg _) ?_
      intro i
      have hp := sumpos (hM i) (hmn i)
      simp only [sub_zero,Real.norm_eq_abs,ProbabilityMeasure.toMeasure_map]
      rw [integral_map ht.measurable.aemeasurable f.continuous.aestronglyMeasurable]
      unfold ν
      rw [empirical_int,empirical_int,div_sub_div_same,abs_div,abs_of_pos hp]
      simp only [hx]
      exact div_le_div_of_nonneg_right (shift_diff (hM i) (hmn i) (fun n => f (x n))
        (fun n => by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (x n))) hp.le
    simpa only [ν,sub_add_cancel,zero_add] using hdiff.add hf
  refine ⟨ht.measurable, ?_⟩
  rw [← ProbabilityMeasure.toMeasure_map, tendsto_nhds_unique h1 h2]


omit [CompactSpace X] in
private lemma supported {M N : ℕ → ℕ} {x : ℕ → X} {T : X → X}
    (ht : Continuous T) (hx : ∀ n, T (x n) = x (n+1))
    (hM : ∀ i, 0 < M i) (hmn : ∀ i, M i ≤ N i)
    {μ : ProbabilityMeasure X}
    (hc : Tendsto (fun i => empirical x (hM i) (hmn i)) atTop (𝓝 μ))
    (hp : MeasurePreserving T (μ : Measure X) μ) :
    ∀ᵐ z ∂(μ : Measure X), ∀ k : ℕ, z ∈ closure (Set.range fun n => x (n+k)) := by
  have horb : ∀ᵐ z ∂(μ : Measure X), z ∈ closure (Set.range x) := by
    rw [ae_iff]
    let G := (closure (Set.range x))ᶜ
    have hG : IsOpen G := isClosed_closure.isOpen_compl
    have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hc hG
    have hz (i : ℕ) : (empirical x (hM i) (hmn i) : Measure X) G = 0 := by
      unfold empirical
      simp only [ProbabilityMeasure.coe_mk, sum_apply, smul_apply, smul_eq_mul]
      apply sum_eq_zero
      intro n _
      have hn : x n ∉ G := fun hh => hh (subset_closure (Set.mem_range_self n))
      rw [Measure.dirac_apply,Set.indicator_of_notMem hn,mul_zero]
    simp only [hz,liminf_const] at h
    exact le_antisymm h bot_le
  rw [ae_all_iff]
  intro k
  have he : Set.MapsTo T^[k] (Set.range x) (Set.range fun n => x (n+k)) := by
    rintro _ ⟨n,rfl⟩
    refine ⟨n,?_⟩
    induction k with
    | zero => simp
    | succ k ih => simp only [Function.iterate_succ_apply',← ih,hx,Nat.add_assoc]
  have h := horb.mono (fun z hz => he.closure (ht.iterate k) hz)
  have h' := (hp.iterate k).measure_preimage
    (isClosed_closure.isOpen_compl.measurableSet.nullMeasurableSet
      (s := (closure (Set.range fun n => x (n+k)))ᶜ))
  rw [ae_iff] at h ⊢
  exact h'.symm.trans h

omit [SecondCountableTopology X] [TopologicalSpace.MetrizableSpace X] in
private lemma clopen_limit {μ : ProbabilityMeasure X} {ν : ℕ → ProbabilityMeasure X}
    (hc : Tendsto ν atTop (𝓝 μ)) {C : Set X} (hC : IsClopen C) :
    Tendsto (fun i => (ν i : Measure X).real C) atTop (𝓝 ((μ : Measure X).real C)) := by
  let f : BoundedContinuousFunction X ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨C.indicator (fun _ => (1:ℝ)), hC.continuous_indicator continuous_const⟩
  have he (ρ : ProbabilityMeasure X) :
      (∫ z, f z ∂(ρ : Measure X)) = (ρ : Measure X).real C := by
    change (∫ z, C.indicator (fun _ => (1:ℝ)) z ∂(ρ : Measure X)) = _
    rw [integral_indicator_const _ hC.isClosed.measurableSet,smul_eq_mul,mul_one]
  simpa only [he] using ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hc f


omit [CompactSpace X] in
private lemma orbit_event (x : ℕ → X) (A : Set ℕ) {M N v d t : ℕ}
    (hM : 0 < M) (hmn : M ≤ N) (hv : 0 < v)
    {C : Set X} (hC : IsClopen C) (hmem : ∀ n, x n ∈ C ↔ v ∣ n ∧ d*n+t ∈ A) :
    v * (empirical x hM hmn : Measure X).real C =
      (∑ l ∈ Ico ((M-1)/v+1) (N/v+1), if d*v*l+t ∈ A then (l:ℝ)⁻¹ else 0) /
        blockMass Set.univ M N := by
  have h := empirical_int x hM hmn (C.indicator (fun _ => (1:ℝ)))
  rw [integral_indicator_const _ hC.isClosed.measurableSet, smul_eq_mul, mul_one] at h
  rw [h, ← mul_div_assoc, mul_sum]
  congr 1
  have he :
      (∑ n ∈ Icc M N, (v:ℝ)*(C.indicator (fun _ => (1:ℝ)) (x n)*(n:ℝ)⁻¹)) =
      ∑ n ∈ (Icc M N).filter (fun n => v ∣ n), if d*n+t ∈ A then (v:ℝ)*(n:ℝ)⁻¹ else 0 := by
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    simp only [Set.indicator_apply,hmem]
    split_ifs <;> simp_all
  rw [he]
  symm
  refine sum_bij (fun l _ => v*l) ?_ ?_ ?_ ?_
  · intro l hl
    obtain ⟨hl1,hl2⟩ := mem_Ico.mp hl
    have h1 := (Nat.div_lt_iff_lt_mul hv).mp (show (M-1)/v < l from hl1)
    have h2 := (Nat.le_div_iff_mul_le hv).mp (show l ≤ N/v by omega)
    rw [mul_comm] at h1 h2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,h2⟩,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hv he
  · intro n hn
    obtain ⟨hn',l,rfl⟩ := mem_filter.mp hn
    obtain ⟨hm,hn⟩ := mem_Icc.mp hn'
    refine ⟨l,mem_Ico.mpr ⟨?_,?_⟩,rfl⟩
    · exact (Nat.div_lt_iff_lt_mul hv).mpr (by rw [mul_comm]; omega)
    · exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hv).mpr (by rwa [mul_comm]))
  · intro l hl
    rw [← mul_assoc d v l, Nat.cast_mul]
    split
    · have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
      rw [mul_inv,← mul_assoc,mul_inv_cancel₀ hv'.ne',one_mul]
    · rfl

private lemma orbit_limit {M N : ℕ → ℕ} {x : ℕ → X} {A : Set ℕ} {δ : ℝ}
    (hM : ∀ i, 0 < M i) (hmn : ∀ i, M i ≤ N i) {μ : ProbabilityMeasure X}
    (hc : Tendsto (fun i => empirical x (hM i) (hmn i)) atTop (𝓝 μ))
    {v d Q : ℕ} (hv : 0 < v)
    (hl : Tendsto (fun i => marginalMass A v (d*v) Q (M i) (N i) /
      blockMass Set.univ (M i) (N i)) atTop (𝓝 δ))
    {C : ℕ → Set X} (hC : ∀ t, IsClopen (C t))
    (hmem : ∀ t n, x n ∈ C t ↔ v ∣ n ∧ d*n+t ∈ A) :
    (∑ t ∈ range Q, v * (μ : Measure X).real (C t)) / (Q:ℝ) = δ := by
  let g (t i : ℕ) := (v:ℝ) * (empirical x (hM i) (hmn i) : Measure X).real (C t)
  have hh : Tendsto (fun i => ∑ t ∈ range Q, g t i) atTop
      (𝓝 (∑ t ∈ range Q, v * (μ : Measure X).real (C t))) :=
    tendsto_finsetSum _ (fun t _ => tendsto_const_nhds.mul (clopen_limit hc (hC t)))
  refine tendsto_nhds_unique (hh.div_const (Q:ℝ)) (hl.congr ?_)
  intro i
  unfold g marginalMass
  simp only [orbit_event x A (hM i) (hmn i) hv (hC _) (hmem _)]
  rw [← sum_div, sum_comm, div_div,div_div,mul_comm (Q:ℝ)]


/-- The invariant probability in the density part of Proposition 2.1.
Its support lies in the positive orbit limit set, and the average
of its prescribed clopen marginals is the original logarithmic density. -/
theorem invariant_marginals {A : Set ℕ} {δ : ℝ} (hδ : Tendsto (windows A) atTop (𝓝 δ))
    {x : ℕ → X} {T : X → X} (ht : Continuous T) (hx : ∀ n, T (x n) = x (n+1)) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ ∧
      (∀ᵐ z ∂μ, ∀ k : ℕ, z ∈ closure (Set.range fun n => x (n+k))) ∧
      ∀ v d Q : ℕ, 0 < v → 0 < d → 0 < Q → d*v ∣ Q →
        ∀ C : ℕ → Set X, (∀ t, IsClopen (C t)) →
          (∀ t n, x n ∈ C t ↔ v ∣ n ∧ d*n+t ∈ A) →
          (∑ t ∈ range Q, v * μ.real (C t)) / (Q:ℝ) = δ := by
  obtain ⟨M,hM,hlim⟩ := marginal_limit hδ
  have hm (R : ℕ) : M (R+1) ≤ M (R+1) * (R+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  obtain ⟨μ,φ,hφ,hc⟩ := CompactSpace.tendsto_subseq
    (fun i => empirical x (hM (i+1)) (hm i))
  let R (i : ℕ) := φ i + 1
  have hr : Tendsto R atTop atTop := tendsto_atTop_mono (fun i => Nat.le_succ (φ i)) hφ.tendsto_atTop
  have hdiv : Tendsto (fun i => blockMass Set.univ (M (R i)) (M (R i) * R i)) atTop atTop := by
    have hlog : Tendsto (fun i => Real.log (R i)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hr)
    refine tendsto_atTop_mono ?_ (tendsto_atTop_add_const_right atTop (-1) hlog)
    intro i
    have hpos := hM (φ i+1)
    have h := (log_bounds hpos (hm (φ i))).1
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at h
    simp only [blockMass,Set.mem_univ,ite_true]
    unfold R
    linarith
  have hp := invariant ht hx (fun i => hM (R i)) (fun i => hm (φ i)) hdiv hc
  refine ⟨μ, inferInstance, hp, supported ht hx (fun i => hM (R i)) (fun i => hm (φ i)) hc hp, ?_⟩
  intro v d Q hv hd hQ hw C hC hmem
  exact orbit_limit (fun i => hM (R i)) (fun i => hm (φ i)) hc hv
    ((hlim v d Q hv hd hQ hw).comp hr) hC hmem


/-- Two-sided symbolic model. The first component records membership of
dn+t in A. The second records divisibility by each positive modulus. -/
abbrev Symbolic := (ℤ × ℕ × ℕ → Bool) × (ℤ × ℕ → Bool)

def symbolicShift : Symbolic ≃ₜ Symbolic where
  toFun y := (fun z => y.1 (z.1+1,z.2), fun z => y.2 (z.1+1,z.2))
  invFun y := (fun z => y.1 (z.1-1,z.2), fun z => y.2 (z.1-1,z.2))
  left_inv := by intro y; simp
  right_inv := by intro y; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def symbolicOrbit (A : Set ℕ) (n : ℕ) : Symbolic :=
  (fun z => decide (((z.2.1:ℤ)*(z.1+n)+z.2.2).toNat ∈ A),
   fun z => decide ((z.2:ℤ)+1 ∣ z.1+n))

lemma symbolic_next (A : Set ℕ) (n : ℕ) :
    symbolicShift (symbolicOrbit A n) = symbolicOrbit A (n+1) := by
  change (fun z : ℤ × ℕ × ℕ => (symbolicOrbit A n).1 (z.1+1,z.2),
      fun z : ℤ × ℕ => (symbolicOrbit A n).2 (z.1+1,z.2)) = _
  simp only [symbolicOrbit,Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1:ℤ) (n:ℤ)]

def clock (v : ℕ) : Set Symbolic := {y | y.2 (0,v-1) = true}
def colourAt (d t : ℕ) : Set Symbolic := {y | y.1 (0,d,t) = true}

lemma clock_clopen (v : ℕ) : IsClopen (clock v) :=
  (isClopen_discrete {true}).preimage (f := fun y : Symbolic => y.2 (0,v-1)) (by fun_prop)

lemma colour_clopen (d t : ℕ) : IsClopen (colourAt d t) :=
  (isClopen_discrete {true}).preimage (f := fun y : Symbolic => y.1 (0,d,t)) (by fun_prop)

lemma symbolic_mem (A : Set ℕ) {v : ℕ} (hv : 0 < v) (d t n : ℕ) :
    symbolicOrbit A n ∈ clock v ∩ colourAt d t ↔ v ∣ n ∧ d*n+t ∈ A := by
  have hv' : ((v-1:ℕ) : ℤ)+1 = v := by omega
  have he : ((d:ℤ)*n+t).toNat = d*n+t := by
    rw [← Int.natCast_mul, ← Int.natCast_add, Int.toNat_natCast]
  simp [symbolicOrbit,clock,colourAt,hv',he, Int.natCast_dvd_natCast]



/-- The measure used to prescribe the one-coordinate probabilities in
Proposition 2.1, on a concrete symbolic model. -/
theorem symbolic_marginals {A : Set ℕ} {δ : ℝ} (hδ : Tendsto (windows A) atTop (𝓝 δ)) :
    ∃ μ : Measure Symbolic, IsProbabilityMeasure μ ∧ MeasurePreserving symbolicShift μ μ ∧
      (∀ᵐ z ∂μ, ∀ k : ℕ, z ∈ closure (Set.range fun n => symbolicOrbit A (n+k))) ∧
      ∀ v d Q : ℕ, 0 < v → 0 < d → 0 < Q → d*v ∣ Q →
        (∑ t ∈ range Q, v * μ.real (clock v ∩ colourAt d t)) / (Q:ℝ) = δ := by
  obtain ⟨μ,hμ,hp,hs,hm⟩ := invariant_marginals hδ symbolicShift.continuous (symbolic_next A)
  refine ⟨μ,hμ,hp,hs,?_⟩
  intro v d Q hv hd hQ hw
  exact hm v d Q hv hd hQ hw (fun t => clock v ∩ colourAt d t)
    (fun t => (clock_clopen v).inter (colour_clopen d t)) (symbolic_mem A hv d)

end BLMS.Endpoint
end

namespace BLMS
noncomputable section
open MeasureTheory Filter Finset Topology
open scoped Classical

open Endpoint

/-- Density one suffices for every finite family of affine conditions, with
arbitrarily large common arguments. -/
theorem simultaneous {A : Set ℕ} (hδ : Tendsto (windows A) atTop (𝓝 (1:ℝ)))
    (D T K : ℕ) : ∃ n : ℕ, K < n ∧ ∀ d : ℕ, 0 < d → d ≤ D →
      ∀ t : ℕ, t ≤ T → d*n+t ∈ A := by
  obtain ⟨μ,hμ,_,hs,hm⟩ := symbolic_marginals hδ
  let C := fun d t => clock 1 ∩ colourAt d t
  have ho (d t : ℕ) : IsOpen (C d t) :=
    (clock_clopen 1).isOpen.inter (colour_clopen d t).isOpen
  have hall : ∀ᵐ z ∂μ, ∀ d t : ℕ, 0 < d → z ∈ C d t := by
    refine ae_all_iff.mpr fun d => ae_all_iff.mpr fun t => ?_
    by_cases hd : 0 < d
    · let Q := d*(t+1)
      have hQ : 0 < Q := by unfold Q; positivity
      have ht : t ∈ range Q := mem_range.mpr (by
        exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ hd))
      have hs' := hm 1 d Q one_pos hd hQ (by simp [Q])
      simp only [Nat.cast_one, one_mul] at hs'
      have heq : μ.real (C d t) = 1 := by
        refine le_antisymm measureReal_le_one (le_of_not_gt fun hlt => ?_)
        have he := sum_lt_sum (s := range Q) (f := fun i => μ.real (C d i))
          (g := fun _ => (1:ℝ)) (fun _ _ => measureReal_le_one) ⟨t,ht,hlt⟩
        simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at he
        exact (ne_of_lt ((div_lt_one (by positivity : (0:ℝ) < Q)).mpr he)) hs'
      have hz : μ (C d t)ᶜ = 0 := by
        apply (measureReal_eq_zero_iff (by finiteness)).mp
        rw [measureReal_compl (ho d t).measurableSet, heq]
        simp
      exact (show ∀ᵐ z ∂μ, z ∈ C d t from ae_iff.mpr hz).mono fun z hz _ => hz
    · exact Eventually.of_forall fun z hd' => (hd hd').elim
  obtain ⟨z,hz,hc⟩ := (hs.and hall).exists
  let O := ⋂ d ∈ Icc 1 D, ⋂ t ∈ range (T+1), C d t
  have hop : IsOpen O :=
    isOpen_biInter_finset fun d _ => isOpen_biInter_finset fun t _ => ho d t
  have hzO : z ∈ O := Set.mem_iInter₂.mpr fun d hd =>
    Set.mem_iInter₂.mpr fun t _ => hc d t (mem_Icc.mp hd).1
  obtain ⟨_,hm',n,rfl⟩ := mem_closure_iff.mp (hz (K+1)) O hop hzO
  refine ⟨n + (K+1), by omega, ?_⟩
  intro d hd hd' t ht
  exact ((symbolic_mem A one_pos d t _).mp
    (Set.mem_iInter₂.mp (Set.mem_iInter₂.mp hm' d (mem_Icc.mpr ⟨hd,hd'⟩))
      t (mem_range.mpr (by omega)))).2

end
end BLMS
namespace BLMS
open Endpoint Filter Topology

/-- At full Banach logarithmic density every pair of bounded positive
coefficients works on the same infinite set, for any prescribed shift.
The diagonal terms are included. -/
theorem full_density {A : Set ℕ} (hδ : Tendsto (windows A) atTop (𝓝 (1:ℝ))) (L t : ℕ) :
    ∃ B : Set ℕ, B.Infinite ∧ (∀ x ∈ B, 0 < x) ∧
    ∀ a b : ℕ, 0 < a → a ≤ L → 0 < b → b ≤ L →
      ∀ x ∈ B, ∀ y ∈ B, a*x + b*y + t ∈ A := by
  choose step hlt hhit using fun K : ℕ => simultaneous hδ (L+L) (L*K+t) K
  let x (i : ℕ) := step^[i] 0
  have hsucc (i : ℕ) : x (i+1) = step (x i) := Function.iterate_succ_apply' step i 0
  have hmono : StrictMono x := strictMono_nat_of_lt_succ fun i => by
    rw [hsucc]
    exact hlt _
  have hseq : StrictMono (fun i => x (i+1)) :=
    fun _ _ hij => hmono (Nat.add_lt_add_right hij 1)
  refine ⟨Set.range (fun i => x (i+1)),Set.infinite_range_of_injective hseq.injective,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact hmono (Nat.succ_pos i)
  · rintro a b ha ha' hb hb' _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    change a*x (i+1) + b*x (j+1) + t ∈ A
    rcases lt_trichotomy i j with h | rfl | h
    · have hle : a*x (i+1) + t ≤ L*x j + t :=
        Nat.add_le_add_right (Nat.mul_le_mul ha' (hmono.monotone h)) _
      rw [Nat.add_comm (a*x (i+1)), Nat.add_assoc, hsucc j]
      exact hhit (x j) b hb (by omega) _ hle
    · rw [← Nat.add_mul,hsucc]
      exact hhit _ (a+b) (by omega) (by omega) _ (by omega)
    · have hle : b*x (j+1) + t ≤ L*x i + t :=
        Nat.add_le_add_right (Nat.mul_le_mul hb' (hmono.monotone h)) _
      rw [Nat.add_assoc, hsucc i]
      exact hhit (x i) a ha (by omega) _ hle

end BLMS


/-!
# Simultaneous approximation by ergodic probabilities

Embed invariant probabilities in the product of their continuous test
integrals. Krein–Milman gives finite convex approximation in this product.
Splitting a measure at an invariant set shows that each extreme point
is ergodic. This avoids choosing a system extension measurably in the
density argument of Proposition 2.1.
-/

open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal
noncomputable section
namespace BLMS.Components

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.MetrizableSpace X]

private abbrev Test (X : Type*) [TopologicalSpace X] := BoundedContinuousFunction X ℝ

private def moments (μ : ProbabilityMeasure X) : Test X → ℝ :=
  fun f => ∫ z, f z ∂(μ : Measure X)

private def family (T : X ≃ₜ X) (S : Set X) : Set (ProbabilityMeasure X) :=
  {μ | MeasurePreserving T (μ : Measure X) μ ∧ (μ : Measure X) Sᶜ = 0}

omit [TopologicalSpace.MetrizableSpace X] in
private lemma moments_cts : Continuous (moments (X:=X)) :=
  continuous_pi fun f => ProbabilityMeasure.continuous_integral f

private lemma moments_inj : Function.Injective (moments (X:=X)) := by
  intro μ ν he
  have h : Tendsto (fun _ : ℕ => μ) atTop (𝓝 ν) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_
    intro f
    change Tendsto (fun _ => moments μ f) atTop (𝓝 (moments ν f))
    rw [he]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds h

private lemma closed_family (T : X ≃ₜ X) {S : Set X} (hs : IsClosed S) :
    IsClosed (family T S) := by
  rw [isClosed_iff_forall_filter]
  intro μ F hne hF hμ
  have he : ∀ᶠ ν in F, ν ∈ family T S := le_principal_iff.mp hF
  have hl : Tendsto id F (𝓝 μ) := tendsto_id'.mpr hμ
  constructor
  · have ht : Tendsto (fun ν => ν.map T) F (𝓝 (μ.map T)) :=
      ((ProbabilityMeasure.continuous_map T.continuous).tendsto μ).mono_left hμ
    have h : μ.map T = μ := by
      refine tendsto_nhds_unique (ht.congr' ?_) hl
      filter_upwards [he] with ν hν
      apply Subtype.ext
      exact (ProbabilityMeasure.toMeasure_map ν (f := T)).trans hν.1.map_eq
    refine ⟨T.measurable, ?_⟩
    rw [← ProbabilityMeasure.toMeasure_map,h]
  · have hh := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hl hs.isOpen_compl
    have hzero : Tendsto (fun ν : ProbabilityMeasure X => (ν : Measure X) Sᶜ) F (𝓝 0) :=
      tendsto_const_nhds.congr' (he.mono fun ν hν => hν.2.symm)
    exact le_antisymm (hh.trans (hzero.liminf_eq.le)) bot_le


omit [TopologicalSpace.MetrizableSpace X] in
private lemma moments_add {μ ν ρ : ProbabilityMeasure X} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : (ρ : Measure X) =
      ENNReal.ofReal a • (μ : Measure X) + ENNReal.ofReal b • (ν : Measure X)) :
    a • moments μ + b • moments ν = moments ρ := by
  funext f
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, moments]
  rw [he, integral_add_measure
      ((f.integrable _).smul_measure ENNReal.ofReal_ne_top)
      ((f.integrable _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb,smul_eq_mul,smul_eq_mul]

omit [TopologicalSpace.MetrizableSpace X] in
private lemma convex_family (T : X ≃ₜ X) (S : Set X) :
    Convex ℝ (moments '' family T S) := by
  rintro _ ⟨μ,hμ,rfl⟩ _ ⟨ν,hν,rfl⟩ a b ha hb hab
  let ρ := ENNReal.ofReal a • (μ : Measure X) + ENNReal.ofReal b • (ν : Measure X)
  have hp : IsProbabilityMeasure ρ := by
    constructor
    simp only [ρ,add_apply,smul_apply,smul_eq_mul,measure_univ,mul_one]
    rw [← ENNReal.ofReal_add ha hb,hab,ENNReal.ofReal_one]
  refine ⟨⟨ρ,hp⟩, ⟨⟨T.measurable, ?_⟩,?_⟩, (moments_add ha hb rfl).symm⟩
  · change Measure.map T ρ = ρ
    unfold ρ
    rw [Measure.map_add _ _ T.measurable,Measure.map_smul _ T.measurable.aemeasurable,
      Measure.map_smul _ T.measurable.aemeasurable,hμ.1.map_eq,hν.1.map_eq]
  · change ρ Sᶜ = 0
    simp [ρ,hμ.2,hν.2]


omit [TopologicalSpace.MetrizableSpace X] in
private lemma part {T : X ≃ₜ X} {S : Set X} {μ : ProbabilityMeasure X}
    (hμ : μ ∈ family T S) {s : Set X} (hs : (μ : Measure X) s ≠ 0)
    (he : T ⁻¹' s =ᵐ[(μ : Measure X)] s) :
    ∃ ν ∈ family T S, ENNReal.ofReal ((μ : Measure X).real s) • (ν : Measure X) =
       (μ : Measure X).restrict s := by
  let m := (μ : Measure X) s
  let ν := m⁻¹ • (μ : Measure X).restrict s
  have hf : m ≠ ∞ := measure_ne_top _ _
  have hp : IsProbabilityMeasure ν := by
    constructor
    simp only [ν, smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hs hf
  refine ⟨⟨ν,hp⟩, ⟨?_,?_⟩,?_⟩
  · have h := hμ.1.restrict_preimage_emb T.measurableEmbedding s
    rw [Measure.restrict_congr_set he] at h
    exact h.smul_measure m⁻¹
  · have hz : (μ : Measure X).restrict s Sᶜ = 0 := by
      exact le_antisymm ((Measure.restrict_le_self (μ := (μ : Measure X)) (s:=s) Sᶜ).trans hμ.2.le) bot_le
    change ν Sᶜ = 0
    simp [ν,hz]
  · change ENNReal.ofReal m.toReal • (m⁻¹ • _) = _
    rw [ENNReal.ofReal_toReal hf,smul_smul,ENNReal.mul_inv_cancel hs hf, one_smul]

private lemma extreme_ergodic {T : X ≃ₜ X} {S : Set X} {μ : ProbabilityMeasure X}
    (hμ : μ ∈ family T S) (he : moments μ ∈ Set.extremePoints ℝ (moments '' family T S)) :
    Ergodic T (μ : Measure X) := by
  refine ⟨hμ.1,⟨?_⟩⟩
  intro s hs hpre
  rw [eventuallyEmptyOrUniv_iff,ae_iff,ae_iff]
  change (μ : Measure X) sᶜ = 0 ∨ (μ : Measure X) sᶜᶜ = 0
  rw [compl_compl]
  by_cases h₁ : (μ : Measure X) s = 0
  · exact Or.inr h₁
  by_cases h₂ : (μ : Measure X) sᶜ = 0
  · exact Or.inl h₂
  obtain ⟨ν,hν,hνe⟩ := part hμ h₁ hpre
  obtain ⟨ρ,hρ,hρe⟩ := part hμ h₂ hpre.compl
  have ha : 0 < (μ : Measure X).real s := ENNReal.toReal_pos h₁ (measure_ne_top _ _)
  have hb : 0 < (μ : Measure X).real sᶜ := ENNReal.toReal_pos h₂ (measure_ne_top _ _)
  have hab : (μ : Measure X).real s + (μ : Measure X).real sᶜ = 1 := by
    rw [measureReal_add_measureReal_compl₀ hs,probReal_univ]
  have hh : (μ : Measure X) = ENNReal.ofReal ((μ : Measure X).real s) • (ν : Measure X) +
      ENNReal.ofReal ((μ : Measure X).real sᶜ) • (ρ : Measure X) := by
    rw [hνe,hρe,Measure.restrict_add_restrict_compl₀ hs]
  have hd : ν = μ := moments_inj (he.2 (Set.mem_image_of_mem _ hν) (Set.mem_image_of_mem _ hρ)
    ⟨_,_,ha,hb,hab,moments_add ha.le hb.le hh⟩)
  subst ν
  have he' := congrArg (fun m : Measure X => m sᶜ) hνe
  rw [smul_apply, smul_eq_mul,Measure.restrict_apply₀' hs, Set.compl_inter_self,measure_empty] at he'
  exact False.elim ((mul_ne_zero (ENNReal.ofReal_pos.mpr ha).ne' h₂) he')


variable [CompactSpace X]

/-- A finite list of continuous test integrals can be approximated
simultaneously by the same convex combination of ergodic probabilities,
all concentrated on the given closed set. -/
theorem ergodic_approximation {T : X ≃ₜ X} {S : Set X} (hs : IsClosed S)
    {μ : Measure X} [IsProbabilityMeasure μ]
    (hp : MeasurePreserving T μ μ) (hm : μ Sᶜ = 0)
    {ι : Type*} [Finite ι] (f : ι → BoundedContinuousFunction X ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (ν : J → ProbabilityMeasure X),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
      (∀ j, Ergodic T (ν j : Measure X) ∧ (ν j : Measure X) Sᶜ = 0) ∧
      ∀ i, |(∑ j, w j * ∫ z, f i z ∂(ν j : Measure X)) - ∫ z, f i z ∂μ| < ε := by
  let m : ProbabilityMeasure X := ⟨μ, inferInstance⟩
  let K := moments '' family T S
  have hc : IsCompact K := (closed_family T hs).isCompact.image moments_cts
  have hk : moments m ∈ closure (convexHull ℝ (Set.extremePoints ℝ K)) := by
    rw [closure_convexHull_extremePoints hc (convex_family T S)]
    exact Set.mem_image_of_mem _ (show m ∈ family T S from ⟨hp,hm⟩)
  let U := ⋂ i : ι, {g : Test X → ℝ | |g (f i) - moments m (f i)| < ε}
  have hu : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_lt ((continuous_apply (f i)).sub continuous_const).abs continuous_const
  have hm' : moments m ∈ U := by simp [U,hε]
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hk U hu hm'
  obtain ⟨J,hJ,w,z,hw,hw',hz,hz'⟩ := mem_convexHull_iff_exists_fintype.mp hy'
  have hj (j : J) : ∃ ν ∈ family T S, moments ν = z j := (hz j).1
  choose ν hν hν' using hj
  refine ⟨J,hJ,w,ν,hw,hw',fun j => ⟨extreme_ergodic (hν j) ?_,(hν j).2⟩,?_⟩
  · rw [hν']
    exact hz j
  · intro i
    have h : |y (f i) - moments m (f i)| < ε := Set.mem_iInter.mp hy i
    rw [← hz', Finset.sum_apply] at h
    simp only [Pi.smul_apply,smul_eq_mul,← hν'] at h
    exact h


/-- For finitely many complete averages of clopen events, one convex
combination works for all the prescribed marginal probabilities. -/
theorem event_approximation {T : X ≃ₜ X} {S : Set X} (hs : IsClosed S)
    {μ : Measure X} [IsProbabilityMeasure μ]
    (hp : MeasurePreserving T μ μ) (hm : μ Sᶜ = 0)
    {ι : Type*} [Finite ι] (C : ι → ℕ → Set X) (hc : ∀ i t, IsClopen (C i t))
    (v Q : ι → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (ν : J → ProbabilityMeasure X),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
      (∀ j, Ergodic T (ν j : Measure X) ∧ (ν j : Measure X) Sᶜ = 0) ∧
      ∀ i, |(∑ j, w j * ((∑ t ∈ range (Q i), v i * (ν j : Measure X).real (C i t)) / (Q i:ℝ))) -
        (∑ t ∈ range (Q i), v i * μ.real (C i t)) / (Q i:ℝ)| < ε := by
  let g (i : ι) (t : ℕ) (z : X) :=
    (v i:ℝ) * (C i t).indicator (fun _ => (1:ℝ)) z
  have hg (i : ι) (t : ℕ) : Continuous (g i t) :=
    continuous_const.mul ((hc i t).continuous_indicator continuous_const)
  let f (i : ι) : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun z => (∑ t ∈ range (Q i), g i t z) / (Q i:ℝ),
      (continuous_finsetSum _ (fun t _ => hg i t)).div_const _⟩
  have he (i : ι) (ρ : Measure X) [IsProbabilityMeasure ρ] :
      ∫ z, f i z ∂ρ = (∑ t ∈ range (Q i), v i * ρ.real (C i t)) / (Q i:ℝ) := by
    change (∫ z, (∑ t ∈ range (Q i), g i t z) / (Q i:ℝ) ∂ρ) = _
    rw [integral_div, integral_finsetSum _ (fun t _ =>
      (hg i t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    congr 1
    apply sum_congr rfl
    intro t _
    unfold g
    rw [integral_const_mul, integral_indicator_const _ (hc i t).isClosed.measurableSet, smul_eq_mul, mul_one]
  obtain ⟨J,hJ,w,ν,hw,hw',hν,hh⟩ := ergodic_approximation hs hp hm f hε
  refine ⟨J,hJ,w,ν,hw,hw',hν,fun i => ?_⟩
  simpa only [he] using hh i


open BLMS.Endpoint

/-- The finite convex approximation in the density part of Proposition 2.1.
For any finitely many triples (v,d,Q), all the corresponding marginal
identities hold up to ε with the same weights and ergodic measures. -/
theorem symbolic_approximation {A : Set ℕ} {δ : ℝ} (hδ : Tendsto (windows A) atTop (𝓝 δ))
    {ι : Type*} [Finite ι] (v d Q : ι → ℕ)
    (hv : ∀ i, 0 < v i) (hd : ∀ i, 0 < d i) (hQ : ∀ i, 0 < Q i)
    (hw : ∀ i, d i * v i ∣ Q i) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (ν : J → ProbabilityMeasure Symbolic),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
      (∀ j, Ergodic symbolicShift (ν j : Measure Symbolic) ∧
        (∀ᵐ z ∂(ν j : Measure Symbolic), ∀ k : ℕ,
          z ∈ closure (Set.range fun n => symbolicOrbit A (n+k)))) ∧
      ∀ i, |(∑ j, w j * ((∑ t ∈ range (Q i),
        v i * (ν j : Measure Symbolic).real (clock (v i) ∩ colourAt (d i) t)) / (Q i:ℝ))) - δ| < ε := by
  obtain ⟨μ,hμ,hp,hs,hm⟩ := symbolic_marginals hδ
  let S := ⋂ k : ℕ, closure (Set.range fun n => symbolicOrbit A (n+k))
  have hS : IsClosed S := isClosed_iInter fun _ => isClosed_closure
  have hS' : μ Sᶜ = 0 := by
    change μ {z | ¬z ∈ S} = 0
    rw [← ae_iff]
    exact hs.mono fun z hz => Set.mem_iInter.mpr hz
  let C := fun (i : ι) (t : ℕ) => clock (v i) ∩ colourAt (d i) t
  have hc (i : ι) (t : ℕ) : IsClopen (C i t) :=
    (clock_clopen (v i)).inter (colour_clopen (d i) t)
  obtain ⟨J,hJ,w,ν,hw',hw'',hν,hh⟩ := event_approximation hS hp hS' C hc v Q hε
  refine ⟨J,hJ,w,ν,hw',hw'',fun j => ⟨(hν j).1,?_⟩,?_⟩
  · have hz : ∀ᵐ z ∂(ν j : Measure Symbolic), z ∈ S := ae_iff.mpr (hν j).2
    exact hz.mono fun z hz => Set.mem_iInter.mp hz
  · intro i
    have h := hh i
    unfold C at h
    rw [hm _ _ _ (hv i) (hd i) (hQ i) (hw i)] at h
    exact h

end BLMS.Components
end


namespace BLMS
noncomputable section
open Filter Finset MeasureTheory Topology
open scoped Classical
abbrev Sample := ℕ → Bool
def dilate (u : ℕ) (s : Sample) : Sample := fun n => s (u*n)
def hit (n : ℕ) : Set Sample := {s | s n = true}

def Reads (A : Set ℕ) (L t : ℕ) (K : ℕ → Sample) : Prop :=
  ∃ B : Set ℕ, B.Infinite ∧ (∀ x ∈ B, 0 < x) ∧
    ∀ x ∈ B, ∀ y ∈ B, y < x → ∀ f : ℕ, f ≤ L → ∀ d : ℕ, 0 < d → d ≤ f →
      (K f d = true ↔ d*x + (f-d)*y + t ∈ A)

def Test (diag : Bool) (a b : ℕ) : Set Sample :=
  if diag then (hit a ∩ hit b) ∩ hit (a+b) else hit a ∩ hit b

def Score (F : Finset (ℕ × ℕ)) (diag : Bool) (K : ℕ → Sample) : ℝ :=
  (F.filter (fun z => K (z.1+z.2) ∈ Test diag z.1 z.2)).card

def Attains (A : Set ℕ) (F : Finset (ℕ × ℕ)) (diag : Bool) (r : ℝ) : Prop :=
  ∃ (L Q : ℕ) (v : ℕ → ℝ), 0 < Q ∧ (∀ z ∈ F, z.1+z.2 ≤ L) ∧
    r * Q ≤ ∑ i ∈ range Q, v i ∧
    ∀ t : ℕ, ∃ K : ℕ → Sample, Reads A L t K ∧ v (t%Q) ≤ Score F diag K

def Expect (μ : ProbabilityMeasure Sample) (F : Finset (ℕ × ℕ)) (diag : Bool) (u : ℕ) : ℝ :=
  ∑ z ∈ F, (μ : Measure Sample).real ((dilate u) ⁻¹' Test diag z.1 z.2)

def Supports (A : Set ℕ) (μ : ProbabilityMeasure Sample) : Prop :=
  ∀ (F : Finset (ℕ × ℕ)), (∀ z ∈ F, 0 < z.1 ∧ 0 < z.2) →
    ∀ (diag : Bool) (u : ℕ), 0 < u → ∀ r : ℝ, r < Expect μ F diag u → Attains A F diag r

end
end BLMS


/-!
# A dilation-invariant law with prescribed marginals

Compactness first gives simultaneous equality of the one-coordinate
probabilities. Dyadic averages of successive dilates then give an invariant
law. All the averaging takes place inside the given closed family.
-/

open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace BLMS

theorem hit_clopen (n : ℕ) : IsClopen (hit n) :=
  (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply n)

theorem dilate_continuous (u : ℕ) : Continuous (dilate u) :=
  continuous_pi fun n => continuous_apply (u*n)

def Allowed (P : Set (ProbabilityMeasure Sample)) (δ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ L : ℕ, ∃ ν ∈ P, ∀ n : ℕ, 0 < n → n ≤ L →
    |(ν : Measure Sample).real (hit n) - δ| ≤ ε

namespace Laws

private abbrev Law := ProbabilityMeasure Sample

private def ev (f : Sample → ℝ) (μ : Law) := ∫ x, f x ∂(μ : Measure Sample)

private theorem ev_cts {f : Sample → ℝ} (hf : Continuous f) : Continuous (ev f) :=
  ProbabilityMeasure.continuous_integral
    (BoundedContinuousFunction.mkOfCompact (⟨f,hf⟩ : C(Sample,ℝ)))

private def bit (n : ℕ) := (hit n).indicator (fun _ => (1 : ℝ))

private theorem bit_cts (n : ℕ) : Continuous (bit n) :=
  (hit_clopen n).continuous_indicator continuous_const

private theorem ev_bit (n : ℕ) (μ : Law) : ev (bit n) μ = (μ : Measure Sample).real (hit n) := by
  unfold ev bit
  rw [integral_indicator_const _ (hit_clopen n).isClosed.measurableSet,smul_eq_mul,mul_one]

private theorem bit_dilate (n u : ℕ) : bit n ∘ dilate u = bit (u*n) := by
  ext s
  unfold bit
  rw [Function.comp_apply]
  by_cases h : s ∈ hit (u*n)
  · rw [Set.indicator_of_mem (show dilate u s ∈ hit n from h), Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem (show dilate u s ∉ hit n from h), Set.indicator_of_notMem h]

private theorem commute (f : Sample → ℝ) (u v : ℕ) :
    (f ∘ dilate u) ∘ dilate v = (f ∘ dilate v) ∘ dilate u := by
  ext s
  change f (dilate u (dilate v s)) = f (dilate v (dilate u s))
  congr 1
  ext n
  simp [dilate, Nat.mul_left_comm]

private def Half (P : Set Law) : Prop :=
  ∀ μ ∈ P, ∀ ν ∈ P, ∃ σ ∈ P, ∀ f : Sample → ℝ, Continuous f →
    ev f σ = (ev f μ + ev f ν)/2

private def Stable (P : Set Law) : Prop :=
  ∀ μ ∈ P, ∀ u : ℕ, 0 < u → ∃ ν ∈ P, ∀ f : Sample → ℝ, Continuous f →
    ev f ν = ev (f ∘ dilate u) μ

private def Fixed (μ : Law) (u : ℕ) : Prop :=
  ∀ f : Sample → ℝ, Continuous f → ev (f ∘ dilate u) μ = ev f μ

private theorem exact_marginals {P : Set Law} {δ : ℝ} (hp : IsClosed P)
    (ha : Allowed P δ) : ∃ μ ∈ P, ∀ n : ℕ, 0 < n → ev (bit n) μ = δ := by
  choose μ hm hh using fun m : ℕ => ha ((1/2:ℝ)^m) (by positivity) m
  obtain ⟨ν,hν,φ,hφ,ht⟩ := hp.isCompact.tendsto_subseq hm
  refine ⟨ν,hν,fun n hn => ?_⟩
  have hl := (((ev_cts (bit_cts n)).tendsto ν).comp ht).sub_const δ
  have hr := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).comp hφ.tendsto_atTop
  have hle : |ev (bit n) ν - δ| ≤ 0 := by
    apply le_of_tendsto_of_tendsto hl.abs hr
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop n)] with m hnm
    change |ev (bit n) (μ (φ m)) - δ| ≤ (1/2:ℝ)^(φ m)
    rw [ev_bit]
    exact hh (φ m) n hn hnm
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- The law obtained by averaging the first 2^m iterates differs from its
image only through the two end terms. -/
private theorem fixed {P : Set Law} (hp : IsClosed P) (hne : P.Nonempty)
    (hm : Half P) (hd : Stable P) (u : ℕ) (hu : 0 < u) :
    ∃ μ ∈ P, Fixed μ u := by
  obtain ⟨x,hx⟩ := hne
  have avg (m : ℕ) : ∃ y ∈ P, ∃ r : ℕ, 0 < r ∧
      ∀ f : Sample → ℝ, Continuous f →
        ev (f ∘ dilate u) y - ev f y =
          (1/2 : ℝ)^m * (ev (f ∘ dilate r) x - ev f x) := by
    induction m with
    | zero => exact ⟨x,hx,u,hu,by simp⟩
    | succ m ih =>
      obtain ⟨y,hy,r,hr,hf⟩ := ih
      obtain ⟨z,hz,hz'⟩ := hd y hy r hr
      obtain ⟨w,hw,hw'⟩ := hm y hy z hz
      refine ⟨w,hw,r*r,Nat.mul_pos hr hr,fun f h => ?_⟩
      have h' := hf (f ∘ dilate r) (h.comp (dilate_continuous r))
      have hsq : (f ∘ dilate r) ∘ dilate r = f ∘ dilate (r*r) := by
        ext s
        simp only [Function.comp_apply]
        congr 1
        ext n
        simp [dilate,mul_assoc]
      rw [hsq,commute f r u] at h'
      rw [hw' _ (h.comp (dilate_continuous u)), hw' _ h, hz' _ (h.comp (dilate_continuous u)),
        hz' _ h, pow_succ]
      linarith [hf f h]
  choose y hy r hr hfr using avg
  obtain ⟨μ,hμ,φ,hφ,ht⟩ := hp.isCompact.tendsto_subseq hy
  refine ⟨μ,hμ,fun f hf => ?_⟩
  obtain ⟨z,_,hz⟩ := hp.isCompact.exists_isMaxOn ⟨x,hx⟩
    (((ev_cts hf).sub (continuous_const (y := ev f x))).abs.continuousOn)
  have hl := (((ev_cts (hf.comp (dilate_continuous u))).tendsto μ).comp ht).sub
    (((ev_cts hf).tendsto μ).comp ht)
  have hr' := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const |ev f z - ev f x|).comp hφ.tendsto_atTop
  rw [zero_mul] at hr'
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply le_of_tendsto_of_tendsto hl.abs hr'
  filter_upwards with m
  change |ev (f ∘ dilate u) (y (φ m)) - ev f (y (φ m))| ≤
    (1/2:ℝ)^(φ m) * |ev f z - ev f x|
  obtain ⟨w,hw,hw'⟩ := hd x hx (r (φ m)) (hr _)
  rw [hfr _ _ hf,← hw' _ hf,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1/2:ℝ)^(φ m))]
  exact mul_le_mul_of_nonneg_left (hz hw) (by positivity)

private theorem simultaneous {P : Set Law} {δ : ℝ} (hp : IsClosed P)
    (hm : Half P) (hd : Stable P) (ha : Allowed P δ) :
    ∃ μ ∈ P, (∀ n : ℕ, 0 < n → ev (bit n) μ = δ) ∧ (∀ u : ℕ, 0 < u → Fixed μ u) := by
  let K (m : ℕ) : Set Law := {μ | μ ∈ P ∧ (∀ n : ℕ, 0 < n → ev (bit n) μ = δ) ∧
    (∀ u : ℕ, 0 < u → u ≤ m → Fixed μ u)}
  have hc (m : ℕ) : IsClosed (K m) := by
    unfold K Fixed
    simp only [Set.ofPred_and,Set.ofPred_forall,Set.ofPred_mem_eq]
    refine hp.inter (IsClosed.inter (isClosed_iInter fun n => isClosed_iInter fun _ =>
      isClosed_eq (ev_cts (bit_cts n)) continuous_const) ?_)
    refine isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun f => isClosed_iInter fun hf => ?_
    exact isClosed_eq (ev_cts (hf.comp (dilate_continuous u))) (ev_cts hf)
  have hh (m : ℕ) : Half (K m) := by
    rintro x ⟨hx,hx',hxf⟩ y ⟨hy,hy',hyf⟩
    obtain ⟨z,hz,hz'⟩ := hm x hx y hy
    refine ⟨z,⟨hz,?_,?_⟩,hz'⟩
    · intro n hn
      rw [hz' _ (bit_cts n), hx' n hn, hy' n hn]
      ring
    · intro u hu hu' f hf
      rw [hz' _ (hf.comp (dilate_continuous u)),hz' _ hf,
        hxf u hu hu' f hf,hyf u hu hu' f hf]
  have hs (m : ℕ) : Stable (K m) := by
    rintro x ⟨hx,hx',hxf⟩ v hv
    obtain ⟨y,hy,hy'⟩ := hd x hx v hv
    refine ⟨y,⟨hy,?_,?_⟩,hy'⟩
    · intro n hn
      rw [hy' _ (bit_cts n),bit_dilate]
      exact hx' _ (Nat.mul_pos hv hn)
    · intro u hu hu' f hf
      rw [hy' _ (hf.comp (dilate_continuous u)),hy' _ hf,commute]
      exact hxf u hu hu' _ (hf.comp (dilate_continuous v))
  have hne (m : ℕ) : (K m).Nonempty := by
    induction m with
    | zero =>
      obtain ⟨x,hx,hx'⟩ := exact_marginals hp ha
      exact ⟨x,hx,hx',fun _ hu hu' => by omega⟩
    | succ m ih =>
      obtain ⟨x,⟨hx,hx',hxf⟩,he⟩ := fixed (hc m) ih (hh m) (hs m) (m+1) (by omega)
      refine ⟨x,hx,hx',fun u hu hu' => ?_⟩
      rcases eq_or_lt_of_le hu' with rfl | hlt
      · exact he
      exact hxf u hu (by omega)
  have hmono (m : ℕ) : K (m+1) ⊆ K m := by
    rintro x ⟨hx,hx',hxf⟩
    exact ⟨hx,hx',fun u hu hu' => hxf u hu (by omega)⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K hmono hne (hc 0).isCompact hc
  exact ⟨x,(Set.mem_iInter.mp hx 0).1,(Set.mem_iInter.mp hx 0).2.1,
    fun u hu => (Set.mem_iInter.mp hx u).2.2 u hu le_rfl⟩

end Laws
open Laws

/-- A closed family admitting midpoints and all positive dilations contains
an invariant law with the prescribed one-coordinate probabilities, provided
it realizes every finite list of them to arbitrary accuracy. -/
theorem limit_law (P : Set (ProbabilityMeasure Sample)) (δ : ℝ) (hp : IsClosed P)
    (hm : ∀ μ ∈ P, ∀ ν ∈ P, ∃ σ ∈ P, ∀ f : Sample → ℝ, Continuous f →
      (∫ x, f x ∂(σ : Measure Sample)) =
        ((∫ x, f x ∂(μ : Measure Sample)) + (∫ x, f x ∂(ν : Measure Sample)))/2)
    (hd : ∀ μ ∈ P, ∀ u : ℕ, 0 < u → ∃ ν ∈ P,
      MeasurePreserving (dilate u) (μ : Measure Sample) (ν : Measure Sample))
    (ha : Allowed P δ) :
    ∃ μ ∈ P, (∀ n, 0 < n → (μ : Measure Sample).real (hit n) = δ) ∧
      (∀ u, 0 < u → MeasurePreserving (dilate u) (μ : Measure Sample) μ) := by
  have hs : Stable P := by
    intro x hx u hu
    obtain ⟨y,hy,hy'⟩ := hd x hx u hu
    refine ⟨y,hy,fun f hf => ?_⟩
    unfold ev
    rw [← hy'.map_eq,integral_map hy'.measurable.aemeasurable hf.aestronglyMeasurable]
    rfl
  obtain ⟨μ,hμ,hδ,hfix⟩ := Laws.simultaneous hp hm hs ha
  refine ⟨μ,hμ,fun n hn => ?_,fun u hu => ?_⟩
  · rw [← ev_bit]
    exact hδ n hn
  · have hc := (dilate_continuous u).measurable
    refine ⟨hc,ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
    rw [integral_map hc.aemeasurable f.continuous.aestronglyMeasurable]
    exact hfix u hu f f.continuous

end BLMS
end


namespace BLMS
open Filter Finset MeasureTheory Topology
open scoped Classical
noncomputable section

private lemma continuous_scale (u : ℕ) : Continuous (dilate u) :=
  continuous_pi fun n => continuous_apply (u*n)

private lemma clopen_scaledTest (diag : Bool) (a b u : ℕ) :
    IsClopen ((dilate u) ⁻¹' Test diag a b) := by
  have h (n : ℕ) : IsClopen (hit n) :=
    (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply n)
  refine IsClopen.preimage ?_ (continuous_scale u)
  unfold Test
  split
  · exact ((h a).inter (h b)).inter (h (a+b))
  · exact (h a).inter (h b)

theorem expect_cont (F : Finset (ℕ × ℕ)) (diag : Bool) (u : ℕ) :
    Continuous (fun μ => Expect μ F diag u) := by
  refine continuous_finsetSum F fun z _ => ?_
  let S := (dilate u) ⁻¹' Test diag z.1 z.2
  have hS : IsClopen S := clopen_scaledTest diag z.1 z.2 u
  let g : C(Sample, ℝ) := ⟨S.indicator 1,hS.continuous_indicator continuous_const⟩
  refine (ProbabilityMeasure.continuous_integral_of_compactSpace g).congr ?_
  intro μ
  exact integral_indicator_one hS.isOpen.measurableSet

/-- Only strict lower tests occur in the definition, so supports pass to weak limits. -/
theorem supports_closed (A : Set ℕ) : IsClosed {μ | Supports A μ} := by
  refine isClosed_iff_frequently.mpr fun μ hμ F hF diag u hu r hr => ?_
  have h : ∀ᶠ ν in 𝓝 μ, r < Expect ν F diag u :=
    (expect_cont F diag u).continuousAt.eventually (lt_mem_nhds hr)
  obtain ⟨ν,hν,h'⟩ := (hμ.and_eventually h).exists
  exact hν F hF diag u hu r h'

/-- The expectation at the midpoint is bounded by one of the two expectations. -/
theorem supports_mid (A : Set ℕ) : ∀ μ, Supports A μ → ∀ ν, Supports A ν →
    ∃ σ, Supports A σ ∧ ∀ f : Sample → ℝ, Continuous f →
      (∫ x, f x ∂(σ : Measure Sample)) =
        ((∫ x, f x ∂(μ : Measure Sample)) + (∫ x, f x ∂(ν : Measure Sample)))/2 := by
  intro μ hμ ν hν
  let σ : ProbabilityMeasure Sample := ⟨(2 : ENNReal)⁻¹ •
    ((μ : Measure Sample) + (ν : Measure Sample)), ⟨by
      rw [smul_apply, smul_eq_mul, add_apply, measure_univ, measure_univ,
        mul_add, mul_one, ENNReal.inv_two_add_inv_two]⟩⟩
  have avg (f : Sample → ℝ) (hf : Continuous f) :
      (∫ x, f x ∂(σ : Measure Sample)) =
        ((∫ x, f x ∂(μ : Measure Sample)) + (∫ x, f x ∂(ν : Measure Sample)))/2 := by
    have hi := HasCompactSupport.of_compactSpace f
    change ∫ x, f x ∂((2 : ENNReal)⁻¹ • ((μ : Measure Sample) + (ν : Measure Sample))) = _
    rw [integral_smul_measure, integral_add_measure
      (hf.integrable_of_hasCompactSupport hi) (hf.integrable_of_hasCompactSupport hi),
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    ring
  refine ⟨σ,?_,avg⟩
  intro F hF diag u hu r hr
  have he : Expect σ F diag u = (Expect μ F diag u + Expect ν F diag u)/2 := by
    unfold Expect
    rw [← sum_add_distrib, Finset.sum_div]
    refine sum_congr rfl fun z _ => ?_
    let S := (dilate u) ⁻¹' Test diag z.1 z.2
    have hS : IsClopen S := clopen_scaledTest diag z.1 z.2 u
    have hh := avg (S.indicator 1) (hS.continuous_indicator continuous_const)
    simp only [integral_indicator_one hS.isOpen.measurableSet] at hh
    exact hh
  by_cases hm : r < Expect μ F diag u
  · exact hμ F hF diag u hu r hm
  · exact hν F hF diag u hu r (by linarith)

/-- Dilating the law replaces the multiplier in every test by its product with u. -/
theorem supports_dilate (A : Set ℕ) : ∀ μ, Supports A μ → ∀ u : ℕ, 0 < u →
    ∃ ν, Supports A ν ∧ MeasurePreserving (dilate u) (μ : Measure Sample) (ν : Measure Sample) := by
  intro μ hμ u hu
  let ν := μ.map (dilate u)
  have hmap : MeasurePreserving (dilate u) (μ : Measure Sample) (ν : Measure Sample) :=
    ⟨(continuous_scale u).measurable, (ProbabilityMeasure.toMeasure_map μ).symm⟩
  refine ⟨ν,?_,hmap⟩
  intro F hF diag v hv r hr
  have he : Expect ν F diag v = Expect μ F diag (u*v) := by
    have eq : dilate v ∘ dilate u = dilate (u*v) := by
      ext s n
      simp only [Function.comp_apply,dilate,mul_assoc]
    refine sum_congr rfl fun z _ => ?_
    rw [← hmap.measureReal_preimage
      (clopen_scaledTest diag z.1 z.2 v).isOpen.measurableSet.nullMeasurableSet,
      ← Set.preimage_comp, eq]
  rw [he] at hr
  exact hμ F hF diag (u*v) (Nat.mul_pos hu hv) r hr

end
end BLMS


namespace BLMS
open Filter Finset MeasureTheory Topology
open scoped Classical
noncomputable section

/-- Finite approximate marginals and transfer for tests whose two
coefficients have bounded sum, uniformly over the bounded dilations. -/
def FiniteModels (A : Set ℕ) (δ : ℝ) : Prop :=
  ∀ L : ℕ, 0 < L → ∀ ε : ℝ, 0 < ε → ∃ μ : ProbabilityMeasure Sample,
    (∀ n : ℕ, 0 < n → n ≤ L → |(μ : Measure Sample).real (hit n) - δ| ≤ ε) ∧
    ∀ F : Finset (ℕ × ℕ), (∀ z ∈ F, 0 < z.1 ∧ 0 < z.2 ∧ z.1 + z.2 ≤ L) →
      ∀ (diag : Bool) (u : ℕ), 0 < u → u ≤ L →
        ∀ r : ℝ, r + ε < Expect μ F diag u → Attains A F diag r

/-- The limiting law has all the required marginals exactly. The strict
inequality in the transfer property absorbs the vanishing errors. -/
theorem exact_support_of_finite (A : Set ℕ) (δ : ℝ) (h : FiniteModels A δ) :
    ∃ ν : ProbabilityMeasure Sample, Supports A ν ∧
      ∀ n : ℕ, 0 < n → (ν : Measure Sample).real (hit n) = δ := by
  let e (k : ℕ) : ℝ := 1 / ((k:ℝ)+1)
  choose μ hm hs using fun k : ℕ => h (k+1) (by omega) (e k) (by unfold e; positivity)
  obtain ⟨ν,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq μ
  have he : Tendsto (fun k => e (φ k)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  refine ⟨ν,?_,?_⟩
  · intro F hF diag u hu r hr
    let L := max u (F.sup (fun z => z.1 + z.2))
    have hL := hφ.tendsto_atTop.eventually (eventually_ge_atTop L)
    have hex := ((expect_cont F diag u).tendsto ν).comp ht
    obtain ⟨k,hk,hlt⟩ := (hL.and ((he.const_add r).eventually_lt hex
      (show r + 0 < Expect ν F diag u by simpa using hr))).exists
    refine hs (φ k) F ?_ diag u hu ((le_max_left ..).trans (hk.trans (Nat.le_succ _))) r hlt
    intro z hz
    have hsum : z.1 + z.2 ≤ L :=
      (Finset.le_sup (f := fun z => z.1 + z.2) hz).trans (le_max_right ..)
    exact ⟨(hF z hz).1,(hF z hz).2,hsum.trans (hk.trans (Nat.le_succ _))⟩
  · intro n hn
    have hc : Continuous (fun ρ : ProbabilityMeasure Sample =>
        (ρ : Measure Sample).real (hit n)) := by
      let g : C(Sample, ℝ) := ⟨(hit n).indicator 1,
        (hit_clopen n).continuous_indicator continuous_const⟩
      refine (ProbabilityMeasure.continuous_integral_of_compactSpace g).congr ?_
      intro ρ
      exact integral_indicator_one (hit_clopen n).isOpen.measurableSet
    apply sub_eq_zero.mp
    apply abs_nonpos_iff.mp
    apply le_of_tendsto_of_tendsto (((hc.tendsto ν).comp ht).sub_const δ).abs he
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop n)] with k hk
    exact hm (φ k) n hn (hk.trans (Nat.le_succ _))

theorem supports_of_finite (A : Set ℕ) (δ : ℝ) (h : FiniteModels A δ) :
    Allowed {μ | Supports A μ} δ := by
  obtain ⟨ν,hν,hm⟩ := exact_support_of_finite A δ h
  intro ε hε L
  refine ⟨ν,hν,fun n hn _ => ?_⟩
  rw [hm n hn,sub_self,abs_zero]
  exact hε.le

end
end BLMS

namespace BLMS
noncomputable section
open MeasureTheory Filter Finset Topology
open scoped Classical
def GoodPair (A B : Set ℕ) (t : ℕ) (diag : Bool) (z : ℕ × ℕ) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, (diag = true ∨ x ≠ y) → z.1*x + z.2*y + t ∈ A

def Many (η : ℝ) (P : ℕ → Prop) : Prop :=
  ∃ Q : ℕ, 0 < Q ∧ ∃ S : Finset ℕ, S ⊆ range Q ∧ η*Q ≤ (S.card : ℝ) ∧
    ∀ t : ℕ, t % Q ∈ S → P t

lemma Many.exists_shift {η : ℝ} {P : ℕ → Prop} (h : Many η P) (hη : 0 < η) :
    ∃ t, P t := by
  obtain ⟨Q,hQ,S,hS,hcard,hp⟩ := h
  have hc : 0 < S.card := Nat.cast_pos (α := ℝ) |>.mp ((mul_pos hη (by positivity)).trans_le hcard)
  obtain ⟨t,ht⟩ := Finset.card_pos.mp hc
  exact ⟨t,hp t (by rwa [Nat.mod_eq_of_lt (mem_range.mp (hS ht))])⟩

lemma Many.mono {η : ℝ} {P R : ℕ → Prop} (h : Many η P)
    (he : ∀ t, P t → R t) : Many η R := by
  obtain ⟨Q,hQ,S,hS,hcard,hp⟩ := h
  exact ⟨Q,hQ,S,hS,hcard,fun t ht => he t (hp t ht)⟩

/-- Discarding an initial segment leaves one smaller witness for the
diagonal terms and preserves every strict comparison in the reading. -/
private theorem realize_score {A : Set ℕ} {L t : ℕ} {K : ℕ → Sample}
    (F : Finset (ℕ × ℕ)) (diag : Bool) (hr : Reads A L t K)
    (hp : ∀ z ∈ F, 0 < z.1 ∧ 0 < z.2) (hl : ∀ z ∈ F, z.1 + z.2 ≤ L) :
    ∃ B : Set ℕ, B.Infinite ∧ (∀ x ∈ B, 0 < x) ∧
      Score F diag K ≤ ((F.filter (GoodPair A B t diag)).card : ℝ) := by
  obtain ⟨B,hB,hpos,hread⟩ := hr
  obtain ⟨w,hw⟩ := hB.nonempty
  refine ⟨B \ Set.Iic w,hB.sdiff (Set.finite_Iic w),fun x hx => hpos x hx.1,?_⟩
  unfold Score
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hz,ht⟩ := mem_filter.mp hz
  obtain ⟨ha,hb⟩ := hp z hz
  have htest : K (z.1+z.2) ∈ hit z.1 ∧ K (z.1+z.2) ∈ hit z.2 ∧
      (diag = true → K (z.1+z.2) ∈ hit (z.1+z.2)) := by
    cases diag <;> simp [Test] at ht ⊢ <;> tauto
  refine mem_filter.mpr ⟨hz,?_⟩
  intro x hx y hy hxy
  rcases lt_trichotomy y x with hyx | rfl | hyx
  · have h := (hread x hx.1 y hy.1 hyx _ (hl z hz) _ ha (by omega)).mp htest.1
    rwa [Nat.add_sub_cancel_left] at h
  · have hdiag := hxy.resolve_right (by simp)
    have hlt : w < y := lt_of_not_ge hy.2
    have h := (hread y hy.1 w hw hlt _ (hl z hz) _ (by omega) le_rfl).mp (htest.2.2 hdiag)
    simpa [Nat.add_mul] using h
  · have h := (hread y hy.1 x hx.1 hyx _ (hl z hz) _ hb (by omega)).mp htest.2.1
    rwa [Nat.add_sub_cancel, Nat.add_comm (z.2*y)] at h

lemma many_realizations {A : Set ℕ} {μ : ProbabilityMeasure Sample}
    (hs : Supports A μ) (F : Finset (ℕ × ℕ)) (diag : Bool)
    (hp : ∀ z ∈ F, 0 < z.1 ∧ 0 < z.2) {c V : ℝ} (hc : 0 < c)
    (hv : 0 < V) (hf : (F.card : ℝ) ≤ V)
    (havg : c*V ≤ ∑ z ∈ F, (μ : Measure Sample).real (Test diag z.1 z.2)) :
    Many (c/4) (fun t => ∃ B : Set ℕ, B.Infinite ∧ (∀ x ∈ B, 0 < x) ∧
      c/4*V ≤ ((F.filter (GoodPair A B t diag)).card : ℝ)) := by
  have he : c/2*V < Expect μ F diag 1 := by
    have hd : dilate 1 = id := by ext x n; simp [dilate]
    unfold Expect
    simp only [hd,Set.preimage_id]
    exact lt_of_lt_of_le (by nlinarith : c/2*V < c*V) havg
  obtain ⟨L,Q,v,hQ,hl,hsum,hread⟩ := hs F hp diag 1 one_pos _ he
  let S := (range Q).filter fun i => c/4*V ≤ v i
  refine ⟨Q,hQ,S,filter_subset _ _,?_,?_⟩
  · have hub (i : ℕ) (hi : i ∈ range Q) : v i ≤ V := by
      obtain ⟨K,_,hk⟩ := hread i
      rw [Nat.mod_eq_of_lt (mem_range.mp hi)] at hk
      exact hk.trans ((Nat.cast_le.mpr (Finset.card_filter_le ..)).trans hf)
    have hsum' : ∑ i ∈ range Q, v i ≤ (Q:ℝ)*(c/4*V) + (S.card:ℝ)*V := by
      calc
        _ ≤ ∑ i ∈ range Q, (c/4*V + if c/4*V ≤ v i then V else 0) := by
          refine sum_le_sum fun i hi => ?_
          split_ifs with h
          · exact (hub i hi).trans (le_add_of_nonneg_left (by positivity))
          · simpa using (le_of_not_ge h)
        _ = _ := by
          rw [sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
            card_range,nsmul_eq_mul,nsmul_eq_mul]
    apply (mul_le_mul_iff_left₀ hv).mp
    linarith
  · intro t ht
    obtain ⟨K,hr,hk⟩ := hread t
    obtain ⟨B,hB,hpos,hscore⟩ := realize_score F diag hr hp hl
    exact ⟨B,hB,hpos,((mem_filter.mp ht).2.trans hk).trans hscore⟩
end
end BLMS


/-!
# Simultaneous realisation from return averages

Fix a finite set of rows and one array. The comparison of the two ergodic
averages and the positive lower bound on the second are hypotheses here.
The argument extracts arbitrarily late returns and a single infinite set
for all rows, including the diagonal.
-/

namespace BLMS.Realisation
open Finset Filter MeasureTheory Topology
open scoped Classical
noncomputable section

variable {X : Type*} [MeasurableSpace X]

def mean (I : Finset ℕ) (J : Measure X) (z : ℕ → X) (V : ℕ → Set X)
    (F : Set X) : ℝ :=
  (∑ n ∈ I, if z n ∈ F then J.real (F ∩ V n) else 0) / I.card

/-- A comparison of return averages at a clopen test set forces
arbitrarily late positive returns. -/
theorem late {I : ℕ → Finset ℕ} (hI : Tendsto (fun i => (I i).card) atTop atTop)
    {J : Measure X} [IsFiniteMeasure J] {z : ℕ → X} {V : ℕ → Set X} {F : Set X}
    {D : ℕ → ℝ} (h : Tendsto (fun i => mean (I i) J z V F - D i) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hd : ∀ᶠ i in atTop, c ≤ D i) (r : ℕ) :
    ∃ n : ℕ, r < n ∧ z n ∈ F ∧ 0 < J (F ∩ V n) := by
  by_contra! hn
  have hmass (i : ℕ) :
      ∑ n ∈ I i, (if z n ∈ F then J.real (F ∩ V n) else 0) ≤ (r+1:ℝ) * J.real F := by
    calc
      _ ≤ ∑ n ∈ I i, (if n ∈ range (r+1) then J.real F else 0) := by
        refine sum_le_sum fun n _ => ?_
        by_cases hnr : n ∈ range (r+1)
        · rw [ite_eq_left hnr]
          split
          · exact measureReal_mono Set.inter_subset_left
          · exact measureReal_nonneg
        · rw [ite_eq_right hnr]
          split
          · rename_i hz
            have hzero := hn n (by simp at hnr; omega) hz
            simp [measureReal_def, nonpos_iff_eq_zero.mp hzero]
          · exact le_rfl
      _ = (((I i).filter (fun n => n ∈ range (r+1))).card : ℝ) * J.real F := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
        have hcard : ((I i).filter (fun n => n ∈ range (r+1))).card ≤ r+1 :=
          (card_le_card (fun _ hw => (mem_filter.mp hw).2)).trans_eq (card_range _)
        exact_mod_cast hcard
  have hlarge : Tendsto (fun i => ((I i).card:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hI
  obtain ⟨i,h₁,h₂,h₃,h₄⟩ := ((h.eventually (lt_mem_nhds (show -(c/2) < 0 by linarith))).and
    (hd.and ((hlarge.eventually (eventually_gt_atTop ((r+1) * J.real F / (c/2)))).and
    (hlarge.eventually (eventually_gt_atTop 0))))).exists
  have h₅ : c/2 < mean (I i) J z V F := by linarith
  unfold mean at h₅
  have hu := (lt_div_iff₀ h₄).mp h₅
  have hv := (div_lt_iff₀ (by positivity : 0 < c/2)).mp h₃
  linarith [hmass i]

variable [TopologicalSpace X]

/-- Repeated thinning of a single clopen set gives compatible returns at
every previously chosen time. -/
theorem extract (J : Measure X) [IsFiniteMeasure J] (z : ℕ → X) (V : ℕ → Set X)
    (U : Set X) (hU : IsClopen U) (hJ : 0 < J U) (hV : ∀ n, IsClopen (V n))
    (I : ℕ → Finset ℕ) (hI : Tendsto (fun i => (I i).card) atTop atTop)
    (hcomp : ∀ F : Set X, IsClopen F → 0 < J F →
      ∃ D : ℕ → ℝ, Tendsto (fun i => mean (I i) J z V F - D i) atTop (𝓝 0) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ D i) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ i, 0 < s i) ∧ (∀ i, z (s i) ∈ U) ∧
      ∀ i j, j < i → z (s i) ∈ V (s j) := by
  let S := {F : Set X // IsClopen F ∧ 0 < J F}
  have step (F : S) (r : ℕ) : ∃ n, r < n ∧ z n ∈ F.val ∧ 0 < J (F.val ∩ V n) := by
    obtain ⟨D,hd,c,hc,hcd⟩ := hcomp _ F.property.1 F.property.2
    exact late hI hd hc hcd r
  choose t ht using step
  let next (p : S × ℕ) : S × ℕ :=
    let n := t p.1 p.2
    (⟨p.1.val ∩ V n, p.1.property.1.inter (hV n), (ht p.1 p.2).2.2⟩, n)
  let p (i : ℕ) := next^[i] (⟨U,hU,hJ⟩,0)
  let s (i : ℕ) := t (p i).1 (p i).2
  have succ (i : ℕ) : p (i+1) = next (p i) := Function.iterate_succ_apply' _ _ _
  have hp (i : ℕ) : (p (i+1)).2 = s i := by rw [succ]
  have hF (i : ℕ) : (p (i+1)).1.val = (p i).1.val ∩ V (s i) := by rw [succ]
  have hfm : Antitone (fun i => (p i).1.val) := by
    refine antitone_nat_of_succ_le fun i => ?_
    change (p (i+1)).1.val ⊆ (p i).1.val
    rw [hF]
    exact Set.inter_subset_left
  have hmem (i : ℕ) : z (s i) ∈ (p i).1.val := (ht _ _).2.1
  refine ⟨s,strictMono_nat_of_lt_succ ?_,fun i => (Nat.zero_le _).trans_lt (ht _ _).1,
    fun i => hfm (Nat.zero_le i) (hmem i), ?_⟩
  · intro i
    rw [← hp i]
    exact (ht _ _).1
  intro i j hji
  have h' : z (s i) ∈ (p (j+1)).1.val := hfm hji (hmem i)
  rw [hF] at h'
  exact h'.2

/-- Simultaneous observations on all diagonal entries. -/
def diag (L : ℕ) (E : ℕ → ℕ → Set X) : Set X :=
  ⋂ f ∈ Icc 1 L, E f f

/-- Simultaneous translated observations at the off-diagonal entries. -/
def off (L : ℕ) (E : ℕ → ℕ → Set X) (T : X → X) (c : ℕ → ℕ → ℕ)
    (m : ℕ) : Set X :=
  ⋂ f ∈ Icc 1 L, ⋂ d ∈ Ico 1 f, (T^[c f d * m]) ⁻¹' E f d

omit [MeasurableSpace X] in
private theorem finite_clopen (F : ℕ → Set X) (s : Finset ℕ)
    (h : ∀ n ∈ s, IsClopen (F n)) : IsClopen (⋂ n ∈ s, F n) :=
  ⟨isClosed_biInter (fun i hi => (h i hi).isClosed),
    isOpen_biInter_finset (fun i hi => (h i hi).isOpen)⟩

end
end BLMS.Realisation

namespace BLMS
open Realisation MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section

/-- Dynamical data for a single array. Set E f d records the colour K f d.
The assumptions on the averages are the analytic inputs to the return step.
No independence is required, even when two entries share a ratio. -/
structure ReturnData (A : Set ℕ) (L t : ℕ) (K : ℕ → Sample) where
  X : Type
  [meas : MeasurableSpace X]
  [top : TopologicalSpace X]
  J : Measure X
  [fin : IsFiniteMeasure J]
  T : X → X
  cont : Continuous T
  x : X
  a : ℕ
  pos : 0 < a
  c : ℕ → ℕ → ℕ
  coeff : ∀ f d, 0 < d → d < f → f ≤ L → d*c f d = a*(f-d)
  E : ℕ → ℕ → Set X
  clopen : ∀ f d, 0 < d → d ≤ f → f ≤ L → IsClopen (E f d)
  read : ∀ f d, 0 < d → d ≤ f → f ≤ L → ∀ n : ℕ, 0 < n → T^[n] x ∈ E f d →
    (K f d = true ↔ d*n + t ∈ A)
  mass : 0 < J (diag L E)
  I : ℕ → Finset ℕ
  grow : Tendsto (fun i => (I i).card) atTop atTop
  compare : ∀ F : Set X, IsClopen F → 0 < J F →
    ∃ D : ℕ → ℝ, Tendsto (fun i =>
        mean (I i) J (fun n => T^[a*n] x) (off L E T c) F - D i) atTop (𝓝 0) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in atTop, ε ≤ D i

/-- A single infinite set works for every row of a given array. -/
theorem ReturnData.reads {A : Set ℕ} {L t : ℕ} {K : ℕ → Sample}
    (h : ReturnData A L t K) : Reads A L t K := by
  rcases h with @⟨X,mx,tx,J,fJ,T,ht,x,a,ha,c,hc,E,hE,hread,hJ,I,hI,hcomp⟩
  have hU : IsClopen (diag L E) := by
    apply Realisation.finite_clopen
    intro f hf
    obtain ⟨hf₁,hf₂⟩ := mem_Icc.mp hf
    exact hE _ _ hf₁ le_rfl hf₂
  have hV (m : ℕ) : IsClopen (off L E T c m) := by
    apply Realisation.finite_clopen
    intro f hf
    apply Realisation.finite_clopen
    intro d hd
    obtain ⟨hd₁,hd₂⟩ := mem_Ico.mp hd
    exact (hE _ _ hd₁ hd₂.le (mem_Icc.mp hf).2).preimage (ht.iterate _)
  obtain ⟨s,hs,hpos,h₁,h₂⟩ := extract J _ _ _ hU hJ hV I hI hcomp
  have hmono : StrictMono (fun i => a * s i) := fun _ _ hij =>
    Nat.mul_lt_mul_of_pos_left (hs hij) ha
  refine ⟨Set.range (fun i => a * s i), Set.infinite_range_of_injective hmono.injective,
    ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact Nat.mul_pos ha (hpos i)
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hji f hf d hd hdf
  have hp := Nat.mul_pos ha (hpos i)
  have hf' : f ∈ Icc 1 L := mem_Icc.mpr ⟨hd.trans_le hdf,hf⟩
  rcases hdf.eq_or_lt with rfl | hlt
  · simp only [Nat.sub_self, zero_mul, add_zero]
    exact hread d d hd le_rfl hf _ hp (Set.mem_iInter₂.mp (h₁ i) d hf')
  have hhit : T^[c f d * s j + a * s i] x ∈ E f d := by
    rw [Function.iterate_add_apply]
    have hv := h₂ i j (hmono.lt_iff_lt.mp hji)
    exact Set.mem_iInter₂.mp (Set.mem_iInter₂.mp hv f hf') d (mem_Ico.mpr ⟨hd,hlt⟩)
  have hχ := hread f d hd hlt.le hf _ (Nat.add_pos_right _ hp) hhit
  rw [Nat.mul_add, ← Nat.mul_assoc d (c f d), hc f d hd hlt hf] at hχ
  rw [show d * (a * s i) + (f-d) * (a * s j) = a * (f-d) * s j + d * (a * s i) by ring]
  exact hχ

end
end BLMS

namespace BLMS
noncomputable section
open MeasureTheory Filter Finset Topology
open scoped Classical
namespace Rows

def scale (u : ℕ) (z : ℕ × ℕ) := (u*z.1, u*z.2)

lemma scale_inj {u : ℕ} (hu : 0 < u) : Function.Injective (scale u) := by
  intro z w h
  exact Prod.ext (Nat.mul_left_cancel hu (congrArg Prod.fst h))
    (Nat.mul_left_cancel hu (congrArg Prod.snd h))

lemma test (u : ℕ) (z : ℕ × ℕ) (diag : Bool) :
    (dilate u) ⁻¹' Test diag z.1 z.2 = Test diag (scale u z).1 (scale u z).2 := by
  ext w
  cases diag <;> simp [dilate, Test, hit, scale, mul_add]

lemma expect (μ : ProbabilityMeasure Sample) (F : Finset (ℕ × ℕ)) (diag : Bool)
    {u : ℕ} (hu : 0 < u) :
    Expect μ F diag u = Expect μ (F.image (scale u)) diag 1 := by
  unfold Expect
  rw [sum_image (scale_inj hu).injOn]
  refine sum_congr rfl fun z _ => ?_
  rw [test, show dilate 1 = id by ext; simp [dilate],Set.preimage_id]

def restrict (u : ℕ) (K : ℕ → Sample) (f : ℕ) : Sample := dilate u (K (u*f))

lemma score (K : ℕ → Sample) (F : Finset (ℕ × ℕ)) (diag : Bool)
    {u : ℕ} (hu : 0 < u) :
    Score F diag (restrict u K) = Score (F.image (scale u)) diag K := by
  unfold Score
  rw [filter_image,card_image_of_injOn (scale_inj hu).injOn]
  congr 2
  ext z
  rw [mem_filter,mem_filter]
  simp only [restrict,mul_add,scale]
  have h := Set.ext_iff.mp (test u z diag) (K (u*z.1+u*z.2))
  exact and_congr_right fun _ => h

lemma reads {A : Set ℕ} {L t u : ℕ} (hu : 0 < u) {K : ℕ → Sample} (h : Reads A L t K) :
    Reads A (L/u) t (restrict u K) := by
  obtain ⟨B,hB,hp,hr⟩ := h
  have hinj : Function.Injective (fun x : ℕ => u*x) := fun _ _ he => Nat.mul_left_cancel hu he
  refine ⟨(fun x => u*x) '' B,hB.image hinj.injOn,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact Nat.mul_pos hu (hp x hx)
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy f hf d hd hdf
    have h₁ : y < x := (Nat.mul_lt_mul_left hu).mp hxy
    have h₂ : u*f ≤ L := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hu).mp hf
    have e := hr x hx y hy h₁ (u*f) h₂ (u*d) (Nat.mul_pos hu hd) (Nat.mul_le_mul_left u hdf)
    rw [← Nat.mul_sub, mul_assoc, mul_assoc,
      mul_left_comm u d x, mul_left_comm u (f-d) y] at e
    exact e

lemma attains {A : Set ℕ} {F : Finset (ℕ × ℕ)} {diag : Bool} {r : ℝ}
    {u : ℕ} (hu : 0 < u) (h : Attains A (F.image (scale u)) diag r) :
    Attains A F diag r := by
  obtain ⟨L,Q,v,hQ,hL,hv,hw⟩ := h
  refine ⟨L/u,Q,v,hQ,?_,hv,?_⟩
  · intro z hz
    apply (Nat.le_div_iff_mul_le hu).mpr
    rw [mul_comm,mul_add]
    exact hL _ (mem_image_of_mem (scale u) hz)
  · intro t
    obtain ⟨K,hK,h⟩ := hw t
    exact ⟨restrict u K,reads hu hK,by rw [score K F diag hu]; exact h⟩

end Rows

def RowModels (A : Set ℕ) (δ : ℝ) : Prop :=
  ∀ L : ℕ, 0 < L → ∀ ε : ℝ, 0 < ε → ∃ μ : ProbabilityMeasure Sample,
    (∀ n : ℕ, 0 < n → n ≤ L → |(μ : Measure Sample).real (hit n) - δ| ≤ ε) ∧
    ∀ F : Finset (ℕ × ℕ), (∀ z ∈ F, 0 < z.1 ∧ 0 < z.2 ∧ z.1 + z.2 ≤ L) →
      ∀ (diag : Bool) (r : ℝ), r + ε < Expect μ F diag 1 → Attains A F diag r

/-- Lifting a test from coefficients (a,b) to (ua,ub) costs a factor u
in the row bound. Rescaling the realising set preserves the same shifts. -/
theorem finite_of_rows {A : Set ℕ} {δ : ℝ} (h : RowModels A δ) : FiniteModels A δ := by
  intro L hL ε he
  obtain ⟨μ,hm,hf⟩ := h (L*L) (by positivity) ε he
  have hLL : L ≤ L*L := Nat.le_mul_of_pos_left _ hL
  refine ⟨μ,fun n hn hnl => hm n hn (hnl.trans hLL),?_⟩
  intro F hF diag u hu hul r hr
  rw [Rows.expect μ F diag hu] at hr
  refine Rows.attains hu (hf _ ?_ diag r hr)
  intro z hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  obtain ⟨ha,hb,hs⟩ := hF w hw
  refine ⟨Nat.mul_pos hu ha,Nat.mul_pos hu hb,?_⟩
  change u*w.1 + u*w.2 ≤ L*L
  rw [← mul_add]
  exact Nat.mul_le_mul hul hs

end
end BLMS


namespace BLMS
noncomputable section
open MeasureTheory Filter Finset Topology
open scoped Classical
/-- The marginal probabilities are averaged over a full period. For a row
of index f the distribution is taken at b*f, with b common to all rows. -/
def LineLaws (A : Set ℕ) (δ : ℝ) : Prop :=
  ∀ L M : ℕ, 0 < L → 0 < M → ∀ ε : ℝ, 0 < ε →
    ∃ (Q : ℕ) (β : ℕ → ℕ → ProbabilityMeasure Sample), 0 < Q ∧
      (∀ b : ℕ, 0 < b → b ≤ M → ∀ d : ℕ, 0 < d → d ≤ L →
        |(∑ t ∈ range Q, (β b t : Measure Sample).real (hit d)) / Q - δ| ≤ ε) ∧
      ∀ F : Finset (ℕ × ℕ), (∀ z ∈ F, 0 < z.1 ∧ 0 < z.2 ∧ z.1 + z.2 ≤ L) →
        ∀ (diag : Bool) (b : ℕ), 0 < b → b ≤ M → ∀ t : ℕ, ∃ K : ℕ → Sample,
          Reads A L t K ∧ (∑ z ∈ F, (β (b*(z.1+z.2)) (t%Q) : Measure Sample).real
            (Test diag z.1 z.2)) ≤ Score F diag K

namespace Average
open scoped ENNReal

def mean (D : Finset ℕ) (f : ℕ → ℝ) : ℝ := (∑ b ∈ D, f b) / D.card

def mixture {D : Finset ℕ} (hD : D.Nonempty)
    (μ : ℕ → ProbabilityMeasure Sample) : ProbabilityMeasure Sample :=
  ⟨(D.card : ℝ≥0∞)⁻¹ • ∑ b ∈ D, (μ b : Measure Sample), by
    constructor
    have h : D.card ≠ 0 := hD.card_pos.ne'
    rw [smul_apply,sum_apply,smul_eq_mul]
    simp [ENNReal.inv_mul_cancel,h]⟩

lemma mass {D : Finset ℕ} (hD : D.Nonempty) (μ : ℕ → ProbabilityMeasure Sample)
    (T : Set Sample) :
    (mixture hD μ : Measure Sample).real T = mean D (fun b => (μ b : Measure Sample).real T) := by
  change ((D.card : ℝ≥0∞)⁻¹ • ∑ b ∈ D, (μ b : Measure Sample)).real T = _
  unfold mean
  simp only [measureReal_def,smul_apply,sum_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  rw [ENNReal.toReal_sum (f := fun b => (μ b : Measure Sample) T) (fun _ _ => measure_ne_top _ _),div_eq_mul_inv,mul_comm]

lemma near {D : Finset ℕ} (hD : D.Nonempty) (f : ℕ → ℝ) {ε δ : ℝ}
    (h : ∀ b ∈ D, |f b - δ| ≤ ε) : |mean D f - δ| ≤ ε := by
  have hd : (0:ℝ) < D.card := by exact_mod_cast hD.card_pos
  have he : mean D f - δ = (∑ b ∈ D, (f b - δ)) / D.card := by
    unfold mean
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    field_simp
  rw [he,abs_div,abs_of_pos hd,div_le_iff₀ hd,mul_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul D (fun b => |f b - δ|) ε h

lemma pick {D : Finset ℕ} (hD : D.Nonempty) (f : ℕ → ℝ) :
    ∃ b ∈ D, mean D f ≤ f b := by
  obtain ⟨b,hb,hm⟩ := exists_max_image D f hD
  have hd : (0:ℝ) < D.card := by exact_mod_cast hD.card_pos
  refine ⟨b,hb,?_⟩
  unfold mean
  rw [div_le_iff₀ hd,mul_comm]
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul D f (f b) hm

lemma compare {D U : Finset ℕ} (hD : D.Nonempty) {η : ℝ}
    (hu : (U.card : ℝ) ≤ (1+η)*D.card) {f : ℕ} (hf : 0 < f)
    (hin : ∀ b ∈ D, b*f ∈ U) (p : ℕ → ℝ)
    (hp : ∀ b, 0 ≤ p b) (hp' : ∀ b, p b ≤ 1) :
    mean U p ≤ mean D (fun b => p (b*f)) + η := by
  let g (b : ℕ) := b*f
  have sub : D.image g ⊆ U := by
    intro d hd
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hd
    exact hin _ hb
  have inj : Set.InjOn g ↑D := fun _ _ _ _ e => Nat.mul_right_cancel hf e
  have hd : (0:ℝ) < D.card := by exact_mod_cast hD.card_pos
  have hcard := card_image_of_injOn inj
  have hdu : (D.card:ℝ) ≤ U.card := by
    rw [← hcard]
    exact_mod_cast card_le_card sub
  have hs : (∑ b ∈ U \ D.image g, p b) ≤ (U.card : ℝ)-D.card := by
    have e := sum_le_card_nsmul (U \ D.image g) p 1 (fun b _ => hp' b)
    rwa [nsmul_eq_mul,mul_one,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),hcard] at e
  unfold mean
  refine (div_le_div_of_nonneg_left (sum_nonneg fun b _ => hp b) hd hdu).trans ?_
  rw [← sum_sdiff sub, sum_image inj, add_div,add_comm]
  apply add_le_add le_rfl
  rw [div_le_iff₀ hd]
  linarith only [hs,hu]

lemma commute (D U : Finset ℕ) (p : ℕ → ℕ → ℝ) :
    mean D (fun b => mean U (p b)) = mean U (fun t => mean D (fun b => p b t)) := by
  unfold mean
  simp only [← sum_div]
  rw [sum_comm,div_right_comm]

lemma interchange {α : Type*} (F : Finset α) (D : Finset ℕ) (p : α → ℕ → ℝ) :
    (∑ z ∈ F, mean D (p z)) = mean D (fun b => ∑ z ∈ F, p z b) := by
  unfold mean
  rw [← sum_div,sum_comm]

lemma box_card {L : ℕ} {F : Finset (ℕ × ℕ)}
    (hF : ∀ z ∈ F, 0 < z.1 ∧ 0 < z.2 ∧ z.1 + z.2 ≤ L) : F.card ≤ L*L := by
  have hs : F ⊆ Icc 1 L ×ˢ Icc 1 L := by
    intro z hz
    obtain ⟨ha,hb,h⟩ := hF z hz
    simp only [mem_product,mem_Icc]
    omega
  exact (card_le_card hs).trans (by simp [Nat.card_Icc])

end Average

open Average

/-- Averaging a finite family of row laws over the shifts and the
dilations produces one probability law working for all the tests. -/
theorem rows_of_laws {A : Set ℕ} {δ : ℝ} (h : LineLaws A δ) : RowModels A δ := by
  intro L hL ε he
  let η : ℝ := ε / (L*L : ℝ)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨D,U,hD,hp,hU,hu,hin⟩ := folner (Icc 1 L) (fun _ h => (mem_Icc.mp h).1)
    (1+η) (by linarith)
  have hdu : D ⊆ U := fun b hb => by
    simpa only [mul_one] using hin 1 (mem_Icc.mpr ⟨le_rfl,hL⟩) b hb
  let M := U.max' hU
  have hM : 0 < M := hp _ (U.max'_mem hU)
  obtain ⟨Q,β,hQ,hm,hr⟩ := h L M hL hM ε he
  have hq : (range Q).Nonempty := ⟨0,mem_range.mpr hQ⟩
  let ν (b : ℕ) := mixture hq (β b)
  let μ := mixture hU ν
  refine ⟨μ,?_,?_⟩
  · intro n hn hnl
    unfold μ
    rw [mass]
    refine near hU _ fun b hb => ?_
    unfold ν
    rw [mass]
    unfold mean
    rw [card_range]
    exact hm b (hp b hb) (U.le_max' b hb) n hn hnl
  intro F hF diag r hbound
  let p (z : ℕ × ℕ) (b t : ℕ) :=
    (β (b*(z.1+z.2)) t : Measure Sample).real (Test diag z.1 z.2)
  let v (t : ℕ) := mean D (fun b => ∑ z ∈ F, p z b t)
  refine ⟨L,Q,v,hQ,fun z hz => (hF z hz).2.2,?_,?_⟩
  · have cmp : ∀ z ∈ F, (μ : Measure Sample).real (Test diag z.1 z.2) ≤
        mean (range Q) (fun t => mean D (fun b => p z b t)) + η := by
      intro z hz
      obtain ⟨ha,hb,hz'⟩ := hF z hz
      unfold μ
      rw [mass, ← commute D (range Q) (p z)]
      have aux := compare hD hu (show 0 < z.1+z.2 by omega)
        (hin _ (mem_Icc.mpr ⟨by omega,hz'⟩))
        (fun b => (ν b : Measure Sample).real (Test diag z.1 z.2))
        (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one)
      simpa only [ν,mass,p] using aux
    have ev : Expect μ F diag 1 ≤ mean (range Q) v + (F.card : ℝ)*η := by
      unfold Expect
      simp only [show dilate 1 = id by ext; simp [dilate],Set.preimage_id]
      refine (sum_le_sum cmp).trans ?_
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      rw [interchange F (range Q) (fun z t => mean D (fun b => p z b t))]
      simp_rw [interchange F D (fun z b => p z b _)]
      exact le_rfl
    have small : (F.card : ℝ)*η ≤ ε := by
      calc
        _ ≤ (L*L:ℝ)*η := mul_le_mul_of_nonneg_right (by exact_mod_cast box_card hF) hη.le
        _ = _ := by unfold η; field_simp
    have hv : r ≤ mean (range Q) v := by linarith only [hbound,ev,small]
    unfold mean at hv
    rw [card_range,le_div_iff₀ (by positivity)] at hv
    exact hv
  · intro t
    obtain ⟨b,hb,hbt⟩ := pick hD (fun b => ∑ z ∈ F, p z b (t%Q))
    obtain ⟨K,hK,hk⟩ := hr F hF diag b (hp _ (hdu hb)) (U.le_max' _ (hdu hb)) t
    exact ⟨K,hK,hbt.trans hk⟩

end
end BLMS

namespace BLMS
open Filter Finset MeasureTheory Topology
open scoped Classical
noncomputable section

/-- For each scale and shift, the joint law has the prescribed row
probabilities. The same law works for all finite tests. The recurrence
and comparison assumptions are in ReturnData. -/
def Kernels (A : Set ℕ) (δ : ℝ) : Prop :=
  ∀ L M : ℕ, 0 < L → 0 < M → ∀ ε : ℝ, 0 < ε →
  ∃ (Q : ℕ) (β : ℕ → ℕ → ProbabilityMeasure Sample), 0 < Q ∧
    (∀ b : ℕ, 0 < b → b ≤ M → ∀ d : ℕ, 0 < d → d ≤ L →
      |(∑ t ∈ range Q, (β b t : Measure Sample).real (hit d)) / Q - δ| ≤ ε) ∧
    ∀ b : ℕ, 0 < b → b ≤ M → ∀ t : ℕ, ∃ ν : ProbabilityMeasure (ℕ → Sample),
      (∀ᵐ K ∂(ν : Measure (ℕ → Sample)), Nonempty (ReturnData A L t K)) ∧
      ∀ a d : ℕ, 0 < a → 0 < d → a+d ≤ L → ∀ diag : Bool,
        (ν : Measure (ℕ → Sample)).real {K | K (a+d) ∈ Test diag a d} =
          (β (b*(a+d)) (t%Q) : Measure Sample).real (Test diag a d)

private lemma realise_mean {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Integrable f μ) (p : X → Prop)
    (hp : ∀ᵐ x ∂μ, p x) : ∃ x, p x ∧ (∫ y, f y ∂μ) ≤ f x := by
  by_contra! hbad
  let c := ∫ y, f y ∂μ
  have hi : Integrable (fun x => c - f x) μ := (integrable_const c).sub hf
  have hpos : ∀ᵐ x ∂μ, 0 < c - f x := hp.mono fun x hx => sub_pos.mpr (hbad x hx)
  have heq : ∫ x, c - f x ∂μ = 0 := by
    rw [integral_sub (integrable_const c) hf, integral_const, probReal_univ, one_smul, sub_self]
  have hz := (integral_eq_zero_iff_of_nonneg_ae (hpos.mono fun _ hx => hx.le) hi).mp heq
  obtain ⟨x,hx,hzx⟩ := (hpos.and hz).exists
  exact hx.ne' hzx

/-- By integrating each row test, one realisable array attains at least
the mean of the total score. No joint periodicity is required. -/
theorem laws_of_kernels {A : Set ℕ} {δ : ℝ} (h : Kernels A δ) : LineLaws A δ := by
  intro L M hL hM ε hε
  obtain ⟨Q,β,hQ,hm,hν⟩ := h L M hL hM ε hε
  refine ⟨Q,β,hQ,hm,?_⟩
  intro F hF diag b hb hbM t
  obtain ⟨ν,hR,hp⟩ := hν b hb hbM t
  let E (z : ℕ × ℕ) : Set (ℕ → Sample) := {K | K (z.1+z.2) ∈ Test diag z.1 z.2}
  have hhit (d : ℕ) : MeasurableSet (hit d) :=
    (measurableSet_singleton true).preimage (measurable_pi_apply d)
  have hE (z : ℕ × ℕ) : MeasurableSet (E z) := by
    apply MeasurableSet.preimage _ (measurable_pi_apply (z.1+z.2))
    cases diag
    · exact (hhit _).inter (hhit _)
    · exact ((hhit _).inter (hhit _)).inter (hhit _)
  let g (z : ℕ × ℕ) := (E z).indicator (fun _ => (1 : ℝ))
  let μ := (ν : Measure (ℕ → Sample))
  have hg (z : ℕ × ℕ) : Integrable (g z) μ := (integrable_const _).indicator (hE z)
  have hg' : Integrable (fun K => ∑ z ∈ F, g z K) μ :=
    integrable_finsetSum _ fun z _ => hg z
  obtain ⟨K,⟨data⟩,hle⟩ := realise_mean μ hg' _ hR
  refine ⟨K,data.reads,?_⟩
  calc
    _ = ∑ z ∈ F, ∫ Y, g z Y ∂μ := by
      refine sum_congr rfl fun z hz => ?_
      obtain ⟨ha,hd,hL'⟩ := hF z hz
      exact (hp z.1 z.2 ha hd hL' diag).symm.trans (integral_indicator_one (hE z)).symm
    _ = ∫ Y, ∑ z ∈ F, g z Y ∂μ := (integral_finsetSum _ fun z _ => hg z).symm
    _ ≤ ∑ z ∈ F, g z K := hle
    _ = Score F diag K := by
      simp only [g,E,Set.indicator_apply,Set.mem_ofPred_eq,sum_boole,Score]

end
end BLMS


open MeasureTheory Finset
namespace BLMS.Mix
noncomputable section
variable {X : Type*} [MeasurableSpace X] {ι : Type*} [Fintype ι]

/-- A finite convex combination of probability measures. -/
def prob {w : ι → ℝ} (hp : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (μ : ι → ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨∑ i, ENNReal.ofReal (w i) • (μ i : Measure X), by
    constructor
    simp only [sum_apply, smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i), hs, ENNReal.ofReal_one]⟩

lemma toMeasure_prob {w : ι → ℝ} (hp : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (μ : ι → ProbabilityMeasure X) :
    (prob hp hs μ : Measure X) = ∑ i, ENNReal.ofReal (w i) • (μ i : Measure X) := rfl

lemma mass {w : ι → ℝ} (hp : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (μ : ι → ProbabilityMeasure X) (T : Set X) :
    (prob hp hs μ : Measure X).real T = ∑ i, w i * (μ i : Measure X).real T := by
  simp only [measureReal_def, toMeasure_prob, sum_apply, smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum (fun _ _ => by finiteness)]
  exact sum_congr rfl fun i _ => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp i)]

lemma ae {w : ι → ℝ} (hp : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (μ : ι → ProbabilityMeasure X) (P : X → Prop)
    (h : ∀ i, ∀ᵐ x ∂(μ i : Measure X), P x) :
    ∀ᵐ x ∂(prob hp hs μ : Measure X), P x := by
  simp only [ae_iff, toMeasure_prob, sum_apply, smul_apply, smul_eq_mul]
  exact sum_eq_zero fun i _ => by rw [ae_iff.mp (h i), mul_zero]

end
end BLMS.Mix

namespace BLMS
open Filter Finset MeasureTheory Topology Endpoint
open scoped Classical
noncomputable section

/-- Ergodic input for the correspondence argument. The marginal is
prescribed before taking any average over shifts. Periodicity is required
only for the single-row distributions. -/
def ErgodicKernels : Prop :=
  ∀ (A : Set ℕ) (μ : ProbabilityMeasure Symbolic),
    Ergodic symbolicShift (μ : Measure Symbolic) →
    (∀ᵐ z ∂(μ : Measure Symbolic), ∀ k : ℕ, z ∈ closure (Set.range fun n => symbolicOrbit A (n+k))) →
    ∀ L : ℕ, 0 < L → ∃ β : ℕ → ℕ → ProbabilityMeasure Sample,
      (∀ b : ℕ, 0 < b → ∀ d : ℕ, 0 < d → d ≤ L → ∀ t : ℕ,
        let v := b * (L.factorial / d)
        (β b t : Measure Sample).real (hit d) =
          v * (μ : Measure Symbolic).real (clock v ∩ colourAt d t)) ∧
      (∀ b : ℕ, 0 < b → Function.Periodic (β b) (b*L.factorial)) ∧
      ∀ b : ℕ, 0 < b → ∀ t : ℕ, ∃ ν : ProbabilityMeasure (ℕ → Sample),
        (∀ᵐ K ∂(ν : Measure (ℕ → Sample)), Nonempty (ReturnData A L t K)) ∧
        ∀ a d : ℕ, 0 < a → 0 < d → a+d ≤ L → ∀ diag : Bool,
          (ν : Measure (ℕ → Sample)).real {K | K (a+d) ∈ Test diag a d} =
            (β (b*(a+d)) t : Measure Sample).real (Test diag a d)

namespace Mix

def period (L M : ℕ) := M.factorial * L.factorial * L.factorial

lemma period_pos (L M : ℕ) : 0 < period L M :=
  Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)

lemma period_dvd {L M b d : ℕ} (hb : 0 < b) (hm : b ≤ M) (hd : 0 < d) (hl : d ≤ L) :
    d * (b * (L.factorial / d)) ∣ period L M := by
  rw [mul_left_comm, Nat.mul_div_cancel' (Nat.dvd_factorial hd hl)]
  exact dvd_mul_of_dvd_left (mul_dvd_mul (Nat.dvd_factorial hb hm) dvd_rfl) _

lemma period_reduce {X : Type*} (g : ℕ → X) {L M b f : ℕ}
    (hb : 0 < b) (hm : b ≤ M) (hf : 0 < f) (hl : f ≤ L)
    (hg : Function.Periodic g (b*f*L.factorial)) (t : ℕ) :
    g (t % period L M) = g t := by
  have hd : b*f*L.factorial ∣ period L M :=
    mul_dvd_mul (mul_dvd_mul (Nat.dvd_factorial hb hm) (Nat.dvd_factorial hf hl)) dvd_rfl
  obtain ⟨k,hk⟩ := dvd_mul_of_dvd_left hd (t / period L M)
  have e := hg.nat_mul k (t % period L M)
  rw [Nat.cast_id, mul_comm k, ← hk, Nat.mod_add_div] at e
  exact e.symm

end Mix

/-- Applying the ergodic input to a finite collection of components.
The same convex coefficients are used for all the rows and all shifts. -/
theorem kernels_of_ergodic (h : ErgodicKernels) {A : Set ℕ} {δ : ℝ}
    (hδ : Tendsto (Endpoint.windows A) atTop (𝓝 δ)) : Kernels A δ := by
  intro L M hL _ ε he
  let C := ↥(Icc 1 M) × ↥(Icc 1 L)
  let v (i : C) := i.1.val * (L.factorial / i.2.val)
  let d (i : C) := i.2.val
  have hd (i : C) : 0 < d i := (mem_Icc.mp i.2.property).1
  have hv (i : C) : 0 < v i := by
    have hdiv := Nat.dvd_factorial (hd i) (mem_Icc.mp i.2.property).2
    exact Nat.mul_pos (mem_Icc.mp i.1.property).1
      (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos L) hdiv) (hd i))
  have hw (i : C) : d i * v i ∣ Mix.period L M :=
    Mix.period_dvd (mem_Icc.mp i.1.property).1 (mem_Icc.mp i.1.property).2
      (hd i) (mem_Icc.mp i.2.property).2
  obtain ⟨J,_,w,μ,hp,hs,hμ,hm⟩ := Components.symbolic_approximation hδ
    v d (fun _ => Mix.period L M) hv hd (fun _ => Mix.period_pos L M) hw he
  choose β hβ hperiod hν using fun j => h A (μ j) (hμ j).1 (hμ j).2 L hL
  let γ (b t : ℕ) := Mix.prob hp hs (fun j => β j b t)
  refine ⟨Mix.period L M,γ,Mix.period_pos L M,?_,?_⟩
  · intro b hb hbM a ha haL
    let i : C := (⟨b,mem_Icc.mpr ⟨hb,hbM⟩⟩,⟨a,mem_Icc.mpr ⟨ha,haL⟩⟩)
    refine le_trans ?_ (hm i).le
    apply le_of_eq
    congr 2
    unfold γ
    simp only [Mix.mass,hβ _ b hb a ha haL]
    rw [sum_comm,sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum, mul_div_assoc]
  · intro b hb hbM t
    choose ν hn hr using fun j => hν j b hb t
    refine ⟨Mix.prob hp hs ν, Mix.ae hp hs ν _ hn, ?_⟩
    intro a e ha he' hl diag
    unfold γ
    rw [Mix.mass,Mix.mass]
    refine sum_congr rfl fun j _ => ?_
    have hper := Mix.period_reduce (β j (b*(a+e))) hb hbM (by positivity) hl
      (hperiod j _ (by positivity)) t
    rw [hr j a e ha he' hl diag,hper]

end
end BLMS

namespace BLMS
open Filter MeasureTheory Topology Endpoint
open scoped Classical ENNReal
noncomputable section

namespace Joining

abbrev Space := ℕ → Symbolic

def shift (y : Space) : Space := fun v => symbolicShift^[v] (y v)

/-- At coordinate d, use the point indexed by the power cP/d. -/
def row (L c t : ℕ) (y : Space) : Sample := fun d =>
  if 0 < d ∧ d ≤ L then (y (c*(L.factorial/d))).1 (0,d,t) else false

/-- Equal ratios f/d use the same coordinate of the joining. -/
def array (L b t : ℕ) (y : Space) : ℕ → Sample := fun f =>
  if f ≤ L then row L (b*f) t y else fun _ => false

lemma row_meas (L c t : ℕ) : Measurable (row L c t) := by
  refine Measurable.of_eval fun d => ?_
  unfold row
  by_cases h : 0 < d ∧ d ≤ L
  · simp only [h]
    fun_prop
  · simp only [h,ite_false]
    exact measurable_const

lemma array_meas (L b t : ℕ) : Measurable (array L b t) := by
  refine Measurable.of_eval fun f => ?_
  unfold array
  by_cases h : f ≤ L
  · simp only [h,ite_true]
    exact row_meas _ _ _
  · simp only [h,ite_false]
    exact measurable_const

lemma array_finite (L b t : ℕ) : (Set.range (array L b t)).Finite := by
  let R (K : ℕ → Sample) (f d : Fin (L+1)) := K f d
  refine Set.Finite.of_injOn (f:=R) (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
  funext f d
  by_cases hf : f ≤ L
  · by_cases hd : d ≤ L
    · exact congrFun (congrFun h ⟨f,by omega⟩) ⟨d,by omega⟩
    · simp [array,hf,row,hd]
  · simp [array,hf]

lemma array_ae (J : ProbabilityMeasure Space) (L b t : ℕ) (p : (ℕ → Sample) → Prop)
    (h : ∀ᵐ y ∂(J : Measure Space), p (array L b t y)) :
    ∀ᵐ K ∂(J.map (array L b t) : Measure (ℕ → Sample)), p K := by
  have hm : MeasurableSet {K | K ∈ Set.range (array L b t) ∧ p K} :=
    by apply Set.Finite.measurableSet; exact (array_finite L b t).subset (fun _ hk => hk.1)
  rw [ProbabilityMeasure.toMeasure_map]
  have hh := (ae_map_iff (μ := (J : Measure Space))
    (array_meas L b t).aemeasurable hm).mpr (h.mono fun y hy => ⟨⟨y,rfl⟩,hy⟩)
  exact hh.mono fun _ hk => hk.2

/-- The shift identity holds on the whole closure of the orbit. -/
lemma read_eq {A : Set ℕ} {y : Symbolic}
    (hy : y ∈ closure (Set.range (symbolicOrbit A))) (v d t : ℕ) :
    y.1 (0,d,t+d*v) = (symbolicShift^[v] y).1 (0,d,t) := by
  have hc : IsClosed {x : Symbolic |
      x.1 (0,d,t+d*v) = (symbolicShift^[v] x).1 (0,d,t)} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ hc hy
  rintro _ ⟨n,rfl⟩
  have e : symbolicShift^[v] (symbolicOrbit A n) = symbolicOrbit A (n+v) := by
    clear hc
    induction v with
    | zero => simp
    | succ v ih => rw [Function.iterate_succ_apply',ih,symbolic_next, Nat.add_assoc]
  rw [Set.mem_ofPred_eq,e]
  simp only [symbolicOrbit,Nat.cast_add,Nat.cast_mul,zero_add]
  rw [mul_add]
  ring_nf

def Marginals (J : ProbabilityMeasure Space) (μ : ProbabilityMeasure Symbolic) : Prop :=
  ∀ v : ℕ, 0 < v → (J : Measure Space).map (fun y => y v) =
    (v : ℝ≥0∞) • (μ : Measure Symbolic).restrict (clock v)

lemma support {J : ProbabilityMeasure Space} {μ : ProbabilityMeasure Symbolic}
    (hm : Marginals J μ) {A : Set ℕ}
    (hs : ∀ᵐ z ∂(μ : Measure Symbolic), ∀ k : ℕ,
      z ∈ closure (Set.range fun n => symbolicOrbit A (n+k))) :
    ∀ᵐ y ∂(J : Measure Space), ∀ v : ℕ, 0 < v → y v ∈ closure (Set.range (symbolicOrbit A)) := by
  refine ae_all_iff.mpr fun v => ?_
  by_cases hv : 0 < v
  · simp only [hv,true_implies]
    rw [← ae_map_iff (f := fun y : Space => y v) (measurable_pi_apply v).aemeasurable
      (p := fun z => z ∈ closure (Set.range (symbolicOrbit A)))
      isClosed_closure.measurableSet, hm v hv]
    have h : ∀ᵐ z ∂(μ : Measure Symbolic), z ∈ closure (Set.range (symbolicOrbit A)) :=
      hs.mono fun _ hz => hz 0
    have h' := ae_restrict_of_ae (s:=clock v) h
    rw [ae_iff,smul_apply,smul_eq_mul,ae_iff.mp h',mul_zero]
  · simp [hv]

lemma periodic {J : ProbabilityMeasure Space} (hJ : MeasurePreserving shift
    (J : Measure Space) (J : Measure Space)) {A : Set ℕ}
    (hs : ∀ᵐ y ∂(J : Measure Space), ∀ v : ℕ, 0 < v → y v ∈ closure (Set.range (symbolicOrbit A)))
    (L b : ℕ) (hb : 0 < b) :
    Function.Periodic (fun t => J.map (row L b t)) (b*L.factorial) := by
  intro t
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  calc
    _ = (J : Measure Space).map (row L b t ∘ shift) := by
      apply Measure.map_congr
      filter_upwards [hs] with y hy
      funext d
      by_cases h : 0 < d ∧ d ≤ L
      · let v := b * (L.factorial / d)
        have hd := Nat.dvd_factorial h.1 h.2
        have hv : 0 < v := Nat.mul_pos hb (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hd) h.1)
        have e := read_eq (hy v hv) v d t
        rw [show d*v = b*L.factorial by unfold v; rw [mul_left_comm,Nat.mul_div_cancel' hd]] at e
        simpa only [Function.comp_apply,row,ite_eq_left h,shift] using e
      · simp [Function.comp_apply,row,h]
    _ = _ := by rw [← Measure.map_map (row_meas L b t) hJ.measurable,hJ.map_eq]

lemma marginal {J : ProbabilityMeasure Space} {μ : ProbabilityMeasure Symbolic}
    (hm : Marginals J μ) (L b d t : ℕ) (hb : 0 < b) (hd : 0 < d) (hl : d ≤ L) :
    let v := b * (L.factorial / d)
    (J.map (row L b t) : Measure Sample).real (hit d) =
      v * (μ : Measure Symbolic).real (clock v ∩ colourAt d t) := by
  intro v
  have hv : 0 < v := Nat.mul_pos hb
    (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.dvd_factorial hd hl)) hd)
  have hh : MeasurableSet (hit d) :=
    (measurableSet_singleton true).preimage (measurable_pi_apply d)
  have he : row L b t ⁻¹' hit d = (fun y : Space => y v) ⁻¹' colourAt d t := by
    ext y
    simp [row,hd,hl,hit,colourAt,v]
  have hc := (colour_clopen d t).isClosed.measurableSet
  rw [measureReal_def,ProbabilityMeasure.toMeasure_map,Measure.map_apply (row_meas _ _ _) hh,
    he,← Measure.map_apply (measurable_pi_apply v) hc,hm v hv,smul_apply,smul_eq_mul,
    Measure.restrict_apply hc,Set.inter_comm,ENNReal.toReal_mul,ENNReal.toReal_natCast]
  rfl

lemma row_test (J : ProbabilityMeasure Space) (L b t a d : ℕ) (hl : a+d ≤ L)
    (diag : Bool) :
    (J.map (array L b t) : Measure (ℕ → Sample)).real {K | K (a+d) ∈ Test diag a d} =
      (J.map (row L (b*(a+d)) t) : Measure Sample).real (Test diag a d) := by
  have hh (n : ℕ) : MeasurableSet (hit n) :=
    (measurableSet_singleton true).preimage (measurable_pi_apply n)
  have ht : MeasurableSet (Test diag a d) := by
    cases diag
    · exact (hh _).inter (hh _)
    · exact ((hh _).inter (hh _)).inter (hh _)
  have he : MeasurableSet {K : ℕ → Sample | K (a+d) ∈ Test diag a d} :=
    ht.preimage (measurable_pi_apply _)
  rw [measureReal_def,measureReal_def,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (array_meas _ _ _) he, Measure.map_apply (row_meas _ _ _) ht]
  have e : array L b t ⁻¹' {K | K (a+d) ∈ Test diag a d} =
      row L (b*(a+d)) t ⁻¹' Test diag a d := by
    ext y
    simp [array,hl]
  rw [e]

end Joining

/-- The remaining dynamical input. For each fixed row bound, the joining
of the powers has the stated marginals and supplies the return estimates
for the array read from it. -/
def JoiningHyp : Prop :=
  ∀ (A : Set ℕ) (μ : ProbabilityMeasure Symbolic),
    Ergodic symbolicShift (μ : Measure Symbolic) →
    (∀ᵐ z ∂(μ : Measure Symbolic), ∀ k : ℕ, z ∈ closure (Set.range fun n => symbolicOrbit A (n+k))) →
    ∀ L : ℕ, 0 < L → ∃ J : ProbabilityMeasure Joining.Space,
      Joining.Marginals J μ ∧
      MeasurePreserving Joining.shift (J : Measure Joining.Space) (J : Measure Joining.Space) ∧
      ∀ b : ℕ, 0 < b → ∀ t : ℕ, ∀ᵐ y ∂(J : Measure Joining.Space),
        Nonempty (ReturnData A L t (Joining.array L b t y))

/-- No joint periodicity in t is used. Each row separately has period cP
because a step in the product transformation advances its dth coordinate
by cP/d. -/
theorem ergodic_of_joining (h : JoiningHyp) : ErgodicKernels := by
  intro A μ he hs L hL
  obtain ⟨J,hm,hJ,hR⟩ := h A μ he hs L hL
  refine ⟨fun b t => J.map (Joining.row L b t), ?_, ?_, ?_⟩
  · intro b hb d hd hl t
    exact Joining.marginal hm L b d t hb hd hl
  · intro b hb
    exact Joining.periodic hJ (Joining.support hm hs) L b hb
  · intro b hb t
    refine ⟨J.map (Joining.array L b t), Joining.array_ae J L b t _ (hR b hb t), ?_⟩
    intro a d _ _ hl diag
    exact Joining.row_test J L b t a d hl diag

end
end BLMS

namespace BLMS
noncomputable section
open MeasureTheory Filter Finset Topology
open scoped Classical

/-! ## Coefficients with a common infinite set and shift -/

lemma law_of_rows {A : Set ℕ} {δ : ℝ} (hr : RowModels A δ) :
    ∃ μ : ProbabilityMeasure Sample, Supports A μ ∧
      (∀ n, 0 < n → (μ : Measure Sample).real (hit n) = δ) ∧
      (∀ u : ℕ, 0 < u → MeasurePreserving (dilate u) (μ : Measure Sample) μ) :=
  limit_law _ δ (supports_closed A) (supports_mid A) (supports_dilate A)
    (supports_of_finite A δ (finite_of_rows hr))

lemma hit_meas (n : ℕ) (_ : 0 < n) : MeasurableSet (hit n) :=
  (hit_clopen n).isOpen.measurableSet

lemma hit_invar {μ : ProbabilityMeasure Sample}
    (hi : ∀ u, 0 < u → MeasurePreserving (dilate u) (μ : Measure Sample) μ) :
    Rect.Invar (μ : Measure Sample) hit :=
  fun u hu => ⟨dilate u,hi u hu,fun _ _ => rfl⟩

lemma test_invar {μ : ProbabilityMeasure Sample}
    (hi : ∀ u, 0 < u → MeasurePreserving (dilate u) (μ : Measure Sample) μ)
    (diag : Bool) (u a b : ℕ) (hu : 0 < u) (ha : 0 < a) (hb : 0 < b) :
    (μ : Measure Sample).real (Test diag (u*a) (u*b)) =
      (μ : Measure Sample).real (Test diag a b) := by
  have he : Test diag (u*a) (u*b) = dilate u ⁻¹' Test diag a b :=
    (Rows.test u (a,b) diag).symm
  have hm : MeasurableSet (Test diag a b) := by
    cases diag
    · exact (hit_meas a ha).inter (hit_meas b hb)
    · exact ((hit_meas a ha).inter (hit_meas b hb)).inter (hit_meas _ (by omega))
  rw [he, measureReal_def, measureReal_def, (hi u hu).measure_preimage hm.nullMeasurableSet]

def Multipliers (A : Set ℕ) (diag : Bool) (q N : ℕ) (η : ℝ) (t : ℕ) : Prop :=
  ∃ B : Set ℕ, B.Infinite ∧ (∀ x ∈ B, 0 < x) ∧
    η*N ≤ (((Icc 1 N).filter fun m => 2*q ∣ m ∧
      ∀ x ∈ B, ∀ y ∈ B, (diag = true ∨ x ≠ y) → x + m*y + t ∈ A).card : ℝ)

lemma multipliers_of_law {A : Set ℕ} {μ : ProbabilityMeasure Sample}
    (hs : Supports A μ) (diag : Bool) (q : ℕ) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ N : ℕ in atTop, c*N ≤ ∑ m ∈ (Icc 1 N).filter (fun m => 2*q ∣ m),
      (μ : Measure Sample).real (Test diag 1 m)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop, Many η (Multipliers A diag q N η) := by
  refine ⟨c/4,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with N havg hn
  let S := (Icc 1 N).filter fun m => 2*q ∣ m
  let f : ℕ → ℕ × ℕ := fun m => (1,m)
  have hf : Function.Injective f := fun _ _ e => congrArg Prod.snd e
  have hp : ∀ z ∈ S.image f, 0 < z.1 ∧ 0 < z.2 := by
    intro z hz
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
    exact ⟨one_pos,(mem_Icc.mp (mem_filter.mp hm).1).1⟩
  have hsize : ((S.image f).card : ℝ) ≤ N := by
    exact_mod_cast card_image_le.trans ((card_filter_le _ _).trans (by simp [Nat.card_Icc]))
  have hsum : c*N ≤ ∑ z ∈ S.image f, (μ : Measure Sample).real (Test diag z.1 z.2) := by
    rw [sum_image hf.injOn]
    exact havg
  apply (many_realizations hs _ diag hp hc (by positivity) hsize hsum).mono
  rintro t ⟨B,hB,hpos,hcount⟩
  refine ⟨B,hB,hpos,hcount.trans ?_⟩
  have he : ((S.image f).filter (GoodPair A B t diag)) =
      (((Icc 1 N).filter fun m => 2*q ∣ m ∧
        ∀ x ∈ B, ∀ y ∈ B, (diag = true ∨ x ≠ y) → x + m*y + t ∈ A).image f) := by
    rw [filter_image]
    congr 1
    ext m
    simp only [S, mem_filter, and_assoc, GoodPair, f, one_mul]
  rw [he,card_image_of_injective _ hf]

theorem multipliers_off {A : Set ℕ} {δ : ℝ} (hδ : 0 < δ)
    (h : RowModels A δ) (q : ℕ) (hq : 0 < q) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop, Many η (Multipliers A false q N η) := by
  obtain ⟨μ,hs,hm,hi⟩ := law_of_rows h
  obtain ⟨c,hc,hav⟩ := double_average (μ : Measure Sample) hit hit_meas δ hδ hm
    (fun a b => (μ : Measure Sample).real (Test false a b)) (fun _ _ _ _ => rfl)
    (test_invar hi false) q hq
  exact multipliers_of_law hs false q hc hav

theorem multipliers_full {A : Set ℕ} {δ : ℝ} (hδ : 1/2 < δ)
    (h : RowModels A δ) (q : ℕ) (hq : 0 < q) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop, Many η (Multipliers A true q N η) := by
  obtain ⟨μ,hs,hm,hi⟩ := law_of_rows h
  obtain ⟨c,hc,hav⟩ := triple_average (μ : Measure Sample) hit hit_meas δ hδ hm
    (fun a b => (μ : Measure Sample).real (Test true a b)) (fun _ _ _ _ => rfl)
    (test_invar hi true) q hq
  exact multipliers_of_law hs true q hc hav

def WeightedPairs (A : Set ℕ) (H N : ℕ) (η : ℝ) (t : ℕ) : Prop :=
  ∃ B : Set ℕ, B.Infinite ∧ (∀ x ∈ B, 0 < x) ∧
    η*H*N ≤ (((primitive H N).filter fun z =>
      ∀ x ∈ B, ∀ y ∈ B, z.1*x + z.2*y + t ∈ A).card : ℝ)

lemma pairs_of_law {A : Set ℕ} {μ : ProbabilityMeasure Sample}
    (hs : Supports A μ) {c : ℝ} (hc : 0 < c) {H N : ℕ} (hH : 0 < H) (hN : 0 < N)
    (hav : c*H*N ≤ ∑ z ∈ primitive H N,
      (μ : Measure Sample).real ((hit z.1 ∩ hit z.2) ∩ hit (z.1+z.2))) :
    Many (c/4) (WeightedPairs A H N (c/4)) := by
  rw [mul_assoc] at hav
  have he := many_realizations hs (primitive H N) true (fun _ h => primitive_pos h)
    hc (V := (H:ℝ)*N) (by positivity) (by exact_mod_cast primitive_size H N) hav
  apply he.mono
  rintro t ⟨B,hB,hpos,hcount⟩
  refine ⟨B,hB,hpos,?_⟩
  rw [mul_assoc]
  refine hcount.trans_eq ?_
  apply congrArg Nat.cast
  apply congrArg Finset.card
  ext z
  simp [GoodPair]

theorem rectangular {A : Set ℕ} {δ : ℝ} (hδ : 1/3 < δ) (h : RowModels A δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ H₀ : ℕ, 0 < H₀ ∧ ∀ H N : ℕ, H₀ ≤ H → H ≤ N →
      Many η (WeightedPairs A H N η) := by
  obtain ⟨μ,hs,hm,hi⟩ := law_of_rows h
  obtain ⟨c,hc,H₀,hav⟩ := primitive_rect_average (μ : Measure Sample) hit hit_meas
    δ hδ hm (hit_invar hi) egm_unconditional
  refine ⟨c/4, by positivity, H₀+1, by omega, ?_⟩
  intro H N hH hN
  exact pairs_of_law hs hc (by omega) (by omega) (hav H N (by omega) hN)

theorem square {δ : ℝ} (hδ : 1/3 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ A : Set ℕ, RowModels A δ → Many η (WeightedPairs A N N η) := by
  obtain ⟨c,hc,N₀,hav⟩ := primitive_square_uniform egm_unconditional hδ
  refine ⟨c/4,by positivity,N₀+1,by omega,?_⟩
  intro N hN A h
  obtain ⟨μ,hs,hm,hi⟩ := law_of_rows h
  exact pairs_of_law hs hc (by omega) (by omega)
      (hav N (by omega) Sample (μ : Measure Sample) hit hit_meas hm (hit_invar hi))

/-! ## The two positive-density results

The statements below keep the outstanding dynamical hypothesis visible.
The conclusions with Many give a positive proportion of whole residue
classes of shifts. They imply the existential versions that follow.
-/

def HasDensity (A : Set ℕ) (δ : ℝ) : Prop :=
  Tendsto (Endpoint.windows A) atTop (𝓝 δ)

lemma rows_of_joining (hj : JoiningHyp) {A : Set ℕ} {δ : ℝ} (ha : HasDensity A δ) :
    RowModels A δ :=
  rows_of_laws (laws_of_kernels (kernels_of_ergodic (ergodic_of_joining hj) ha))

theorem theorem_1_2_shifts (hj : JoiningHyp) {A : Set ℕ} {δ : ℝ} (ha : HasDensity A δ)
    (q : ℕ) (hq : 0 < q) (diag : Bool) (hδ : if diag then 1/2 < δ else 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop, Many η (Multipliers A diag q N η) := by
  cases diag
  · exact multipliers_off hδ (rows_of_joining hj ha) q hq
  · exact multipliers_full hδ (rows_of_joining hj ha) q hq

theorem theorem_1_3_shifts (hj : JoiningHyp) {A : Set ℕ} {δ : ℝ}
    (ha : HasDensity A δ) (hδ : 1/3 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ H₀ : ℕ, 0 < H₀ ∧ ∀ H N : ℕ, H₀ ≤ H → H ≤ N →
      Many η (WeightedPairs A H N η) :=
  rectangular hδ (rows_of_joining hj ha)

theorem theorem_1_3_uniform_shifts (hj : JoiningHyp) {δ : ℝ} (hδ : 1/3 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ A : Set ℕ, HasDensity A δ → Many η (WeightedPairs A N N η) := by
  obtain ⟨η,hη,n,hn,h⟩ := square hδ
  exact ⟨η,hη,n,hn, fun N hN A hA => h N hN A (rows_of_joining hj hA)⟩

/-- Theorem 1.2, conditional on the dynamical joining.
The restricted conclusion uses both orders of each distinct pair. -/
theorem theorem_1_2_of_joining (hj : JoiningHyp) {A : Set ℕ} {δ : ℝ}
    (ha : HasDensity A δ) (hδ : 0 < δ) (q : ℕ) (hq : 0 < q) :
    (∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop,
      ∃ (B : Set ℕ) (t : ℕ), B.Infinite ∧ (∀ x ∈ B, 0 < x) ∧
        η*N ≤ (((Icc 1 N).filter fun m => 2*q ∣ m ∧
          ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x + m*y + t ∈ A).card : ℝ)) ∧
    (1/2 < δ → ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop,
      ∃ (B : Set ℕ) (t : ℕ), B.Infinite ∧ (∀ x ∈ B, 0 < x) ∧
        η*N ≤ (((Icc 1 N).filter fun m => 2*q ∣ m ∧
          ∀ x ∈ B, ∀ y ∈ B, x + m*y + t ∈ A).card : ℝ)) := by
  constructor
  · obtain ⟨η,hη,h⟩ := theorem_1_2_shifts hj ha q hq false hδ
    refine ⟨η,hη,?_⟩
    filter_upwards [h] with N hn
    obtain ⟨t,B,hB,hp,hc⟩ := hn.exists_shift hη
    refine ⟨B,t,hB,hp,hc.trans_eq ?_⟩
    apply congrArg Nat.cast
    apply congrArg Finset.card
    ext m
    simp
  · intro hd
    obtain ⟨η,hη,h⟩ := theorem_1_2_shifts hj ha q hq true hd
    refine ⟨η,hη,?_⟩
    filter_upwards [h] with N hn
    obtain ⟨t,B,hB,hp,hc⟩ := hn.exists_shift hη
    refine ⟨B,t,hB,hp,hc.trans_eq ?_⟩
    apply congrArg Nat.cast
    apply congrArg Finset.card
    ext m
    simp

/-- Positive part of Theorem 1.3, conditional on the dynamical joining. -/
theorem theorem_1_3_of_joining (hj : JoiningHyp) {A : Set ℕ} {δ : ℝ}
    (ha : HasDensity A δ) (hδ : 1/3 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ H₀ : ℕ, 0 < H₀ ∧ ∀ H N : ℕ, H₀ ≤ H → H ≤ N →
      ∃ (B : Set ℕ) (t : ℕ), B.Infinite ∧ (∀ x ∈ B, 0 < x) ∧
        η*H*N ≤ (((primitive H N).filter fun z =>
          ∀ x ∈ B, ∀ y ∈ B, z.1*x + z.2*y + t ∈ A).card : ℝ) := by
  obtain ⟨η,hη,H₀,hH₀,h⟩ := theorem_1_3_shifts hj ha hδ
  refine ⟨η,hη,H₀,hH₀,?_⟩
  intro H N hH hN
  obtain ⟨t,B,hB,hp,hc⟩ := (h H N hH hN).exists_shift hη
  exact ⟨B,t,hB,hp,hc⟩

/-- In the square case both constants are chosen before the set A. -/
theorem theorem_1_3_uniform_of_joining (hj : JoiningHyp) {δ : ℝ} (hδ : 1/3 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ A : Set ℕ, HasDensity A δ →
      ∀ N : ℕ, N₀ ≤ N → ∃ (B : Set ℕ) (t : ℕ), B.Infinite ∧ (∀ x ∈ B, 0 < x) ∧
        η*N*N ≤ (((primitive N N).filter fun z =>
          ∀ x ∈ B, ∀ y ∈ B, z.1*x + z.2*y + t ∈ A).card : ℝ) := by
  obtain ⟨η,hη,N₀,hN₀,h⟩ := theorem_1_3_uniform_shifts hj hδ
  refine ⟨η,hη,N₀,hN₀,?_⟩
  intro A ha N hN
  obtain ⟨t,B,hB,hp,hc⟩ := (h N hN A ha).exists_shift hη
  exact ⟨B,t,hB,hp,hc⟩

end
end BLMS
