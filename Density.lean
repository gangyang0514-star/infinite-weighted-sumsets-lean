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

/-- The joining property used in this reduction. For each fixed row bound, the joining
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

These reductions display the joining hypothesis explicitly.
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


/-!
# A joining of the symbolic powers

For a positive modulus q take the restriction to clock(q), put a copy
of each point in every coordinate, and sum the images under the first
q simultaneous iterates. For v dividing q the v-th marginal is already
the required conditional probability. Taking q through the factorials
gives a weak limit invariant under the simultaneous shift.
-/

namespace BLMS
open Filter MeasureTheory Finset Topology Endpoint
open scoped Classical ENNReal
noncomputable section

namespace Joining

local instance : BorelSpace Space := Pi.borelSpace (X := fun _ : ℕ => Symbolic)

lemma orbit_clock (A : Set ℕ) {v : ℕ} (hv : 0 < v) (n : ℕ) :
    symbolicOrbit A n ∈ clock v ↔ v ∣ n := by
  have hv' : ((v-1:ℕ) : ℤ)+1 = v := by omega
  simp [symbolicOrbit,clock,hv',Int.natCast_dvd_natCast]

lemma orbit_iterate (A : Set ℕ) (n j : ℕ) :
    symbolicShift^[j] (symbolicOrbit A n) = symbolicOrbit A (n+j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply',ih,symbolic_next,Nat.add_assoc]

private lemma count_one (m : ℕ) {r : ℕ} (hr : 0 < r) :
    ∑ j ∈ range r, (if r ∣ m+j then (1:ℝ≥0∞) else 0) = 1 := by
  let f (j : ℕ) := (m+j)%r
  have hf : Set.InjOn f ↑(range r) := by
    intro a ha b hb h
    exact (Nat.ModEq.add_left_cancel' m (show m+a ≡ m+b [MOD r] from h)).eq_of_lt_of_lt
      (mem_range.mp ha) (mem_range.mp hb)
  have hall : (range r).image f = range r := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injOn hf).ge
    intro x hx
    obtain ⟨d,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ hr)
  have hz : 0 ∈ (range r).image f := by rw [hall]; exact mem_range.mpr hr
  obtain ⟨j,hj,hf0⟩ := mem_image.mp hz
  rw [sum_eq_single_of_mem j hj]
  · exact ite_eq_left (Nat.dvd_of_mod_eq_zero hf0)
  · intro i hi hn
    apply ite_eq_right
    exact fun h => hn (hf hi hj ((Nat.mod_eq_zero_of_dvd h).trans hf0.symm))

private lemma count_many (m k : ℕ) {r : ℕ} (hr : 0 < r) :
    ∑ j ∈ range (k*r), (if r ∣ m+j then (1:ℝ≥0∞) else 0) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    simp only [← add_assoc, count_one (m+k*r) hr, Nat.cast_add, Nat.cast_one]

private lemma count_clock (m : ℕ) {q v : ℕ} (hq : 0 < q) (hv : 0 < v) (hd : v ∣ q) :
    ∑ j ∈ range q, (if q ∣ m+v*j then (1:ℝ≥0∞) else 0) = v * (if v ∣ m then 1 else 0) := by
  by_cases hm : v ∣ m
  · obtain ⟨r,rfl⟩ := hd
    obtain ⟨l,rfl⟩ := hm
    have hr : 0 < r := Nat.pos_of_mul_pos_left hq
    rw [ite_eq_left (dvd_mul_right v l), mul_one]
    simp only [← Nat.mul_add, Nat.mul_dvd_mul_iff_left hv]
    exact count_many l v hr
  · rw [ite_eq_right hm, mul_zero]
    refine sum_eq_zero fun j _ => ite_eq_right ?_
    exact fun h => hm ((Nat.dvd_add_left (dvd_mul_right _ _)).mp (hd.trans h))


private def cell (q j : ℕ) : Set Symbolic := symbolicShift^[j] ⁻¹' clock q

private lemma cell_clopen (q j : ℕ) : IsClopen (cell q j) :=
  (clock_clopen q).preimage (symbolicShift.continuous.iterate j)

private lemma cell_count {A : Set ℕ} {q v : ℕ} (hq : 0 < q) (hv : 0 < v) (hd : v ∣ q)
    {z : Symbolic} (hz : z ∈ closure (Set.range (symbolicOrbit A))) :
    (∑ j ∈ range q, (cell q (v*j)).indicator (fun _ => (1:ℝ≥0∞)) z) =
      v * (clock v).indicator (fun _ => (1:ℝ≥0∞)) z := by
  let f (z : Symbolic) := ∑ j ∈ range q, (cell q (v*j)).indicator (fun _ => (1:ℝ≥0∞)) z
  let g (z : Symbolic) := v * (clock v).indicator (fun _ => (1:ℝ≥0∞)) z
  have hf : Continuous f := continuous_finsetSum _ fun _ _ =>
    (cell_clopen _ _).continuous_indicator continuous_const
  have hg : Continuous g :=
    (ENNReal.continuous_const_mul (ENNReal.natCast_ne_top v)).comp ((clock_clopen v).continuous_indicator continuous_const)
  have he : Set.EqOn f g (Set.range (symbolicOrbit A)) := by
    rintro _ ⟨m,rfl⟩
    simp only [f,g,Set.indicator_apply,cell,Set.mem_preimage,orbit_iterate,
      orbit_clock A hq,orbit_clock A hv]
    exact count_clock m hq hv hd
  exact he.closure hf hg hz

variable {A : Set ℕ} {μ : ProbabilityMeasure Symbolic}

/-- The orbit visits the zero clock value once in each complete period. -/
theorem clock_mass (hp : MeasurePreserving symbolicShift (μ : Measure Symbolic) μ)
    (hs : ∀ᵐ z ∂(μ : Measure Symbolic), ∀ k : ℕ,
      z ∈ closure (Set.range fun n => symbolicOrbit A (n+k)))
    {q : ℕ} (hq : 0 < q) : (q:ℝ≥0∞) * (μ : Measure Symbolic) (clock q) = 1 := by
  let m := (μ : Measure Symbolic)
  have hpoint : (fun z => ∑ j ∈ range q, (cell q j).indicator (fun _ => (1:ℝ≥0∞)) z) =ᵐ[m]
      (fun _ => (1:ℝ≥0∞)) := by
    filter_upwards [hs] with z hz
    have hc : z ∈ closure (Set.range (symbolicOrbit A)) := hz 0
    have h1 : z ∈ clock 1 := by
      refine closure_minimal ?_ (clock_clopen 1).isClosed hc
      rintro _ ⟨n,rfl⟩
      exact (orbit_clock A (by decide : 0 < 1) n).mpr (one_dvd n)
    simpa only [one_mul,Nat.cast_one,Set.indicator_of_mem h1] using
      cell_count hq (by decide : 0 < 1) (one_dvd q) hc
  have hmi (j : ℕ) : MeasurableSet (cell q j) := (cell_clopen _ _).isClosed.measurableSet
  have he := lintegral_congr_ae hpoint
  rw [lintegral_finsetSum _ (fun j _ => measurable_const.indicator (hmi j))] at he
  have hu (j : ℕ) : ∫⁻ z, (cell q j).indicator (fun _ => (1:ℝ≥0∞)) z ∂m = m (clock q) := by
    rw [lintegral_indicator (hmi j),lintegral_const, Measure.restrict_apply_univ, one_mul]
    exact (hp.iterate j).measure_preimage (clock_clopen q).isClosed.measurableSet.nullMeasurableSet
  simpa only [hu,sum_const,card_range,nsmul_eq_mul,lintegral_const,measure_univ,mul_one]
    using he


private lemma cell_sum (hs : ∀ᵐ z ∂(μ : Measure Symbolic), ∀ k : ℕ,
      z ∈ closure (Set.range fun n => symbolicOrbit A (n+k)))
    {q v : ℕ} (hq : 0 < q) (hv : 0 < v) (hd : v ∣ q) (s : Set Symbolic) :
    ∑ j ∈ range q, (μ : Measure Symbolic).restrict (cell q (v*j)) s =
      (v:ℝ≥0∞) * (μ : Measure Symbolic).restrict (clock v) s := by
  let η := (μ : Measure Symbolic).restrict s
  have hpoint : (fun z => ∑ j ∈ range q, (cell q (v*j)).indicator (1 : Symbolic → ℝ≥0∞) z)
      =ᵐ[η] (fun z => (v:ℝ≥0∞) * (clock v).indicator (1 : Symbolic → ℝ≥0∞) z) := by
    filter_upwards [ae_restrict_of_ae (s:=s) hs] with z hz
    exact cell_count hq hv hd (show z ∈ closure (Set.range (symbolicOrbit A)) from hz 0)
  have hc (j : ℕ) := (cell_clopen q (v*j)).isClosed.measurableSet
  have hcl := (clock_clopen v).isClosed.measurableSet
  have he := lintegral_congr_ae hpoint
  have hone : Measurable (1 : Symbolic → ℝ≥0∞) := measurable_const
  rw [lintegral_finsetSum _ (fun j _ => hone.indicator (hc j)),
      lintegral_const_mul _ (hone.indicator hcl),lintegral_indicator_one hcl] at he
  have hu (j : ℕ) : ∫⁻ z, (cell q (v*j)).indicator (1 : Symbolic → ℝ≥0∞) z ∂η =
      (μ : Measure Symbolic).restrict (cell q (v*j)) s := by
    rw [lintegral_indicator_one (hc j), Measure.restrict_apply' (hc j)]
    unfold η
    rw [Measure.restrict_apply (hc j), Set.inter_comm]
  have hv' : η (clock v) = (μ : Measure Symbolic).restrict (clock v) s := by
    unfold η
    rw [Measure.restrict_apply hcl, Measure.restrict_apply' hcl, Set.inter_comm]
  simpa only [hu,hv'] using he

private lemma image_cell (hp : MeasurePreserving symbolicShift (μ : Measure Symbolic) μ)
    (hs : ∀ᵐ z ∂(μ : Measure Symbolic), ∀ k : ℕ,
      z ∈ closure (Set.range fun n => symbolicOrbit A (n+k)))
    {q : ℕ} (hq : 0 < q) (v n : ℕ) (hn : n < q) :
    ((μ : Measure Symbolic).restrict (clock q)).map (symbolicShift^[v*(n+1)]) =
       (μ : Measure Symbolic).restrict (cell q (v*(q-1-n))) := by
  have hm := (hp.iterate (v*(n+1))).restrict_preimage
    (cell_clopen q (v*(q-1-n))).isClosed.measurableSet
  have he : symbolicShift^[v*(n+1)] ⁻¹' cell q (v*(q-1-n)) =ᵐ[(μ : Measure Symbolic)] clock q := by
    filter_upwards [hs] with z hz
    have hcl : IsClosed {y : Symbolic |
        symbolicShift^[v*q] y ∈ clock q ↔ y ∈ clock q} := by
      let g : Symbolic → Bool := fun y => y.2 (0,q-1)
      have hg : Continuous g := by fun_prop
      have ht : IsClosed {y : Symbolic | g (symbolicShift^[v*q] y) = g y} :=
        isClosed_eq (hg.comp (symbolicShift.continuous.iterate _)) hg
      convert ht using 1
      ext y
      simp [g,clock]
    have hh : symbolicShift^[v*q] z ∈ clock q ↔ z ∈ clock q := by
      refine closure_minimal (s := Set.range (symbolicOrbit A)) ?_ hcl (hz 0)
      rintro _ ⟨m,rfl⟩
      simp only [Set.mem_ofPred_eq,orbit_iterate,orbit_clock A hq]
      exact Nat.dvd_add_left (dvd_mul_left _ _)
    change symbolicShift^[v*(q-1-n)] (symbolicShift^[v*(n+1)] z) ∈ clock q ↔ _
    rw [← Function.iterate_add_apply, ← mul_add, show q-1-n+(n+1) = q by omega]
    exact hh
  rw [Measure.restrict_congr_set he] at hm
  exact hm.map_eq


/-- Simultaneous powers of the shift, with one common starting point. -/
def trajectory (n : ℕ) (z : Symbolic) : Space := fun v => symbolicShift^[v*n] z

lemma trajectory_continuous (n : ℕ) : Continuous (trajectory n) :=
  continuous_pi fun _ => symbolicShift.continuous.iterate _

lemma continuous_shift : Continuous shift :=
  continuous_pi fun v => (symbolicShift.continuous.iterate v).comp (continuous_apply v)

lemma trajectory_next (n : ℕ) (z : Symbolic) :
    shift (trajectory n z) = trajectory (n+1) z := by
  ext1 v
  unfold trajectory shift
  rw [Nat.mul_succ, add_comm, Function.iterate_add_apply]

/-- The summands each have mass 1/q. -/
def period (μ : ProbabilityMeasure Symbolic) (q : ℕ) : Measure Space :=
  ∑ n ∈ range q, ((μ : Measure Symbolic).restrict (clock q)).map (trajectory (n+1))

lemma period_prob (hp : MeasurePreserving symbolicShift (μ : Measure Symbolic) μ)
    (hs : ∀ᵐ z ∂(μ : Measure Symbolic), ∀ k : ℕ,
      z ∈ closure (Set.range fun n => symbolicOrbit A (n+k)))
    {q : ℕ} (hq : 0 < q) : IsProbabilityMeasure (period μ q) := by
  constructor
  unfold period
  rw [sum_apply]
  simp only [Measure.map_apply (trajectory_continuous _).measurable MeasurableSet.univ,
    Set.preimage_univ,Measure.restrict_apply_univ,sum_const,card_range,nsmul_eq_mul]
  exact clock_mass hp hs hq

theorem period_marginal (hp : MeasurePreserving symbolicShift (μ : Measure Symbolic) μ)
    (hs : ∀ᵐ z ∂(μ : Measure Symbolic), ∀ k : ℕ,
      z ∈ closure (Set.range fun n => symbolicOrbit A (n+k)))
    {q v : ℕ} (hq : 0 < q) (hv : 0 < v) (hd : v ∣ q) :
    (period μ q).map (fun y => y v) = (v:ℝ≥0∞) • (μ : Measure Symbolic).restrict (clock v) := by
  ext s hm
  rw [Measure.map_apply (measurable_pi_apply (X := fun _ : ℕ => Symbolic) v) hm,smul_apply,smul_eq_mul,
    ← cell_sum hs hq hv hd s, ← sum_range_reflect]
  unfold period
  rw [sum_apply]
  apply sum_congr rfl
  intro n hn
  have h := image_cell hp hs hq v n (mem_range.mp hn)
  rw [← h,Measure.map_apply (trajectory_continuous _).measurable
    (hm.preimage (measurable_pi_apply (X := fun _ : ℕ => Symbolic) v)),
    Measure.map_apply (symbolicShift.continuous.iterate _).measurable hm]
  rfl

private lemma period_test (μ : ProbabilityMeasure Symbolic) (q : ℕ)
    (f : Space → ℝ) (hf : Continuous f) :
    ∫ y, f y ∂period μ q =
      ∑ n ∈ range q, ∫ z in clock q, f (trajectory (n+1) z) ∂(μ : Measure Symbolic) := by
  unfold period
  rw [integral_finsetSum_measure]
  · apply sum_congr rfl
    intro n _
    rw [integral_map (trajectory_continuous _).measurable.aemeasurable hf.aestronglyMeasurable]
  · intro n _
    exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma period_diff (hp : MeasurePreserving symbolicShift (μ : Measure Symbolic) μ)
    (hs : ∀ᵐ z ∂(μ : Measure Symbolic), ∀ k : ℕ,
      z ∈ closure (Set.range fun n => symbolicOrbit A (n+k)))
    {q : ℕ} (hq : 0 < q) (f : BoundedContinuousFunction Space ℝ) :
    |(∫ y, f (shift y) ∂period μ q) - ∫ y, f y ∂period μ q| ≤ 2 * ‖f‖ / q := by
  let g (n : ℕ) := ∫ z in clock q, f (trajectory (n+1) z) ∂(μ : Measure Symbolic)
  have hc : ((μ : Measure Symbolic).restrict (clock q)).real Set.univ = 1 / (q:ℝ) := by
    rw [measureReal_def,Measure.restrict_apply_univ,eq_div_iff (by positivity),mul_comm]
    have h := congrArg ENNReal.toReal (clock_mass hp hs hq)
    simpa using h
  have hb (n : ℕ) : |g n| ≤ ‖f‖ * (1 / (q:ℝ)) := by
    rw [← hc,← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun z => f.norm_coe_le_norm _)
  rw [period_test μ q (fun y => f (shift y)) (f.continuous.comp continuous_shift),period_test μ q _ f.continuous]
  simp only [trajectory_next]
  change |(∑ n ∈ range q, g (n+1)) - ∑ n ∈ range q, g n| ≤ _
  rw [← sum_sub_distrib,sum_range_sub]
  refine ((abs_sub _ _).trans (add_le_add (hb q) (hb 0))).trans ?_
  exact le_of_eq (by ring)


/-- The simultaneous average for modulus k!. -/
def law (μ : ProbabilityMeasure Symbolic) (A : Set ℕ)
    (hp : MeasurePreserving symbolicShift (μ : Measure Symbolic) μ)
    (hs : ∀ᵐ z ∂(μ : Measure Symbolic), ∀ k : ℕ,
      z ∈ closure (Set.range fun n => symbolicOrbit A (n+k))) (k : ℕ) :
    ProbabilityMeasure Space :=
  ⟨period μ k.factorial, period_prob hp hs (Nat.factorial_pos k)⟩

private lemma marginal_limit {hp : MeasurePreserving symbolicShift (μ : Measure Symbolic) μ}
    {hs : ∀ᵐ z ∂(μ : Measure Symbolic), ∀ k : ℕ,
      z ∈ closure (Set.range fun n => symbolicOrbit A (n+k))}
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {J : ProbabilityMeasure Space}
    (hc : Tendsto (law μ A hp hs ∘ φ) atTop (𝓝 J)) : Marginals J μ := by
  intro v hv
  let ν : ProbabilityMeasure Symbolic :=
    ⟨(v:ℝ≥0∞) • (μ : Measure Symbolic).restrict (clock v), by
      constructor
      rw [smul_apply,smul_eq_mul, Measure.restrict_apply_univ]
      exact clock_mass hp hs hv⟩
  let ev (y : Space) := y v
  have hev : Continuous ev := continuous_apply v
  have hh : Tendsto (fun i => (law μ A hp hs (φ i)).map ev) atTop (𝓝 (J.map ev)) :=
    ((ProbabilityMeasure.continuous_map hev).tendsto J).comp hc
  have hh' : Tendsto (fun i => (law μ A hp hs (φ i)).map ev) atTop (𝓝 ν) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hφ.eventually (eventually_ge_atTop v)] with i hi
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact (period_marginal hp hs (Nat.factorial_pos (φ i)) hv (Nat.dvd_factorial hv hi)).symm
  have he := congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hh hh')
  rw [ProbabilityMeasure.toMeasure_map] at he
  exact he

private lemma invariant_limit {hp : MeasurePreserving symbolicShift (μ : Measure Symbolic) μ}
    {hs : ∀ᵐ z ∂(μ : Measure Symbolic), ∀ k : ℕ,
      z ∈ closure (Set.range fun n => symbolicOrbit A (n+k))}
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {J : ProbabilityMeasure Space}
    (hc : Tendsto (law μ A hp hs ∘ φ) atTop (𝓝 J)) :
    MeasurePreserving shift (J : Measure Space) J := by
  let ν (i : ℕ) := law μ A hp hs (φ i)
  have h1 : Tendsto (fun i => (ν i).map shift) atTop (𝓝 (J.map shift)) :=
    ((ProbabilityMeasure.continuous_map continuous_shift).tendsto J).comp hc
  have h2 : Tendsto (fun i => (ν i).map shift) atTop (𝓝 J) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_
    intro f
    have hf := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hc f
    have hdiff : Tendsto (fun i => (∫ z, f z ∂((ν i).map shift : Measure Space)) -
        ∫ z, f z ∂(ν i : Measure Space)) atTop (𝓝 0) := by
      have ht : Tendsto (fun i => (φ i).factorial) atTop atTop :=
        tendsto_atTop_mono (fun _ => Nat.self_le_factorial _) hφ
      have hlim : Tendsto (fun i => 2*‖f‖ / (φ i).factorial) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht)
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ => norm_nonneg _) ?_
      intro i
      simp only [sub_zero,Real.norm_eq_abs,ProbabilityMeasure.toMeasure_map]
      rw [integral_map continuous_shift.measurable.aemeasurable f.continuous.aestronglyMeasurable]
      exact period_diff hp hs (Nat.factorial_pos (φ i)) f
    simpa only [ν, Function.comp_apply,sub_add_cancel,zero_add] using hdiff.add hf
  refine ⟨continuous_shift.measurable, ?_⟩
  rw [← ProbabilityMeasure.toMeasure_map, tendsto_nhds_unique h1 h2]


/-- All coordinates are read along one arithmetic progression. The base
point can be chosen at an arbitrarily large multiple of a prescribed q,
and the common difference can also be made arbitrarily large. -/
def progressions (A : Set ℕ) (q k r : ℕ) : Set Space :=
  {y | ∃ m n : ℕ, k ≤ m ∧ r ≤ n ∧ q ∣ m ∧ y = trajectory n (symbolicOrbit A m)}

private lemma period_support
    (hs : ∀ᵐ z ∂(μ : Measure Symbolic), ∀ k : ℕ,
      z ∈ closure (Set.range fun n => symbolicOrbit A (n+k)))
    {q Q : ℕ} (hQ : 0 < Q) (hd : q ∣ Q) (k : ℕ) :
    ∀ᵐ y ∂period μ Q, y ∈ closure (progressions A q k 0) := by
  refine ae_finsetSum_measure_iff.mpr fun n _ => ?_
  apply (ae_map_iff (trajectory_continuous (n+1)).measurable.aemeasurable
    (p := fun y => y ∈ closure (progressions A q k 0)) isClosed_closure.measurableSet).mpr
  filter_upwards [ae_restrict_of_ae hs,ae_restrict_mem (clock_clopen Q).isClosed.measurableSet]
    with z hz hq
  have ht : z ∈ closure (clock Q ∩ Set.range fun m => symbolicOrbit A (m+k)) :=
    (clock_clopen Q).isOpen.inter_closure ⟨hq,hz k⟩
  apply map_mem_closure (trajectory_continuous (n+1)) ht
  rintro _ ⟨h, m, rfl⟩
  exact ⟨m+k,n+1,by omega,Nat.zero_le _,hd.trans ((orbit_clock A hQ _).mp h),rfl⟩

private lemma support_limit {hp : MeasurePreserving symbolicShift (μ : Measure Symbolic) μ}
    {hs : ∀ᵐ z ∂(μ : Measure Symbolic), ∀ k : ℕ,
      z ∈ closure (Set.range fun n => symbolicOrbit A (n+k))}
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {J : ProbabilityMeasure Space}
    (hc : Tendsto (law μ A hp hs ∘ φ) atTop (𝓝 J)) {q : ℕ} (hq : 0 < q) (k r : ℕ) :
    ∀ᵐ y ∂(J : Measure Space), y ∈ closure (progressions A q k r) := by
  have h0 : ∀ᵐ y ∂(J : Measure Space), y ∈ closure (progressions A q k 0) := by
    let G := (closure (progressions A q k 0))ᶜ
    have hg : IsOpen G := isClosed_closure.isOpen_compl
    have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hc hg
    have hlim : Tendsto (fun i => (law μ A hp hs (φ i) : Measure Space) G) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hφ.eventually (eventually_ge_atTop q)] with i hi
      exact (ae_iff.mp (period_support hs (Nat.factorial_pos (φ i)) (Nat.dvd_factorial hq hi) k)).symm
    exact ae_iff.mpr (le_antisymm (hle.trans hlim.liminf_eq.le) bot_le)
  have hmap : Set.MapsTo shift^[r] (progressions A q k 0) (progressions A q k r) := by
    rintro _ ⟨m,n,hm,_,hd,rfl⟩
    refine ⟨m,n+r,hm,by omega,hd,?_⟩
    induction r with
    | zero => simp
    | succ r ih => rw [Function.iterate_succ_apply',ih,trajectory_next,Nat.add_assoc]
  have h1 := h0.mono fun _ hy => hmap.closure (continuous_shift.iterate r) hy
  have hG : MeasurableSet (closure (progressions A q k r))ᶜ := isClosed_closure.isOpen_compl.measurableSet
  have he := ((invariant_limit hφ hc).iterate r).measure_preimage hG.nullMeasurableSet
  exact ae_iff.mpr (he.symm.trans (ae_iff.mp h1))

/-- In addition to the required marginals, the joining retains joint
approximation by progressions in the original symbolic orbit. -/
theorem simultaneous_joining
    (hp : MeasurePreserving symbolicShift (μ : Measure Symbolic) μ)
    (hs : ∀ᵐ z ∂(μ : Measure Symbolic), ∀ k : ℕ,
      z ∈ closure (Set.range fun n => symbolicOrbit A (n+k))) :
    ∃ J : ProbabilityMeasure Space,
      Marginals J μ ∧ MeasurePreserving shift (J : Measure Space) J ∧
      (∀ᵐ y ∂(J : Measure Space), ∀ q : ℕ, 0 < q → ∀ k r : ℕ,
        y ∈ closure (progressions A q k r)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (law μ A hp hs ∘ φ) atTop (𝓝 J) := by
  let _ : TopologicalSpace.PseudoMetrizableSpace (ProbabilityMeasure Space) :=
    instPseudoMetrizableSpaceProbabilityMeasureOfSeparableSpace Space
  obtain ⟨J,φ,hφ,hc⟩ := CompactSpace.tendsto_subseq (law μ A hp hs)
  refine ⟨J,marginal_limit hφ.tendsto_atTop hc,invariant_limit hφ.tendsto_atTop hc,?_,φ,hφ,hc⟩
  refine ae_all_iff.mpr fun q => ?_
  by_cases hq : 0 < q
  · simp only [hq,true_implies,ae_all_iff]
    exact support_limit hφ.tendsto_atTop hc hq
  · simp [hq]


end Joining

/-- Existence of an invariant joining with the prescribed marginals. -/
theorem basic_joining (A : Set ℕ) (μ : ProbabilityMeasure Symbolic)
    (he : Ergodic symbolicShift (μ : Measure Symbolic))
    (hs : ∀ᵐ z ∂(μ : Measure Symbolic), ∀ k : ℕ,
      z ∈ closure (Set.range fun n => symbolicOrbit A (n+k))) :
    ∃ J : ProbabilityMeasure Joining.Space,
      Joining.Marginals J μ ∧
      MeasurePreserving Joining.shift (J : Measure Joining.Space) (J : Measure Joining.Space) := by
  obtain ⟨J,hm,hJ,-⟩ := Joining.simultaneous_joining he.toMeasurePreserving hs
  exact ⟨J,hm,hJ⟩

end
end BLMS


/-!
# Genericity on intervals and passage to arithmetic subsequences

We first obtain the pointwise ergodic assertion from the maximal ergodic
inequality. A countable collection of clopen sets suffices for the
symbolic model. Each finite orbit segment of a generic point can be
matched on finitely many such tests by a shift of the original point.
-/

namespace BLMS
open Filter MeasureTheory Topology Finset Endpoint
open scoped Classical
noncomputable section

namespace Generic

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {T : X → X}


/-- An observable of negative integral has a.e. bounded partial sums from
above. Unboundedness is invariant, and full measure is ruled out by
the maximal ergodic inequality. -/
private lemma bounded (he : Ergodic T m) {f : X → ℝ} (hf : Measurable f)
    (hi : Integrable f m) (hn : (∫ x, f x ∂m) < 0) :
    ∀ᵐ x ∂m, ∃ K : ℕ, ∀ n : ℕ, birkhoffSum T f n x ≤ (K:ℝ) := by
  let S := {x | ∀ K : ℕ, ∃ n : ℕ, (K:ℝ) < birkhoffSum T f n x}
  have hS : MeasurableSet S := by
    have h : S = ⋂ K : ℕ, ⋃ n : ℕ, {x | (K:ℝ) < birkhoffSum T f n x} := by
      ext; simp [S]
    rw [h]
    exact MeasurableSet.iInter fun K => MeasurableSet.iUnion fun n =>
      measurableSet_lt measurable_const (measurable_birkhoffSum he.measurable hf)
  have inv : T ⁻¹' S =ᵐ[m] S := by
    refine ae_of_all _ fun x => ?_
    constructor
    · intro hx K
      obtain ⟨k,hk⟩ := exists_nat_gt ((K:ℝ)-f x)
      obtain ⟨n,hn'⟩ := hx k
      refine ⟨n+1,?_⟩
      rw [birkhoffSum_succ',Pi.add_apply,Function.comp_apply]
      linarith
    · intro hx K
      obtain ⟨k,hk⟩ := exists_nat_gt ((K:ℝ)+f x)
      obtain ⟨n,hn'⟩ := hx k
      cases n with
      | zero => simp [birkhoffSum] at hn'; linarith [Nat.cast_nonneg (α:=ℝ) k]
      | succ n =>
        rw [birkhoffSum_succ',Pi.add_apply,Function.comp_apply] at hn'
        exact ⟨n, by linarith⟩
  rcases eventuallyEmptyOrUniv_iff.mp (he.toPreErgodic.aeconst_set hS.nullMeasurableSet inv)
      with h | h
  · have hs : ∀ᵐ x ∂m, x ∈ {z | 0 < birkhoffSumSup T f z} := by
      filter_upwards [h] with x hx
      obtain ⟨n,hn'⟩ := hx 0
      have ht : (0:ℝ) < birkhoffSum T f n x := by simpa using hn'
      exact (EReal.coe_pos.mpr ht).trans_le (le_iSup (fun k => (↑(birkhoffSum T f k x) : EReal)) n)
    have hm := setIntegral_birkhoffSumSup_nonneg m he.toMeasurePreserving hi
    rw [Measure.restrict_eq_self_of_ae_mem hs] at hm
    exact (hn.not_ge hm).elim
  · filter_upwards [h] with x hx
    change ¬ ∀ K : ℕ, ∃ n : ℕ, (K:ℝ) < birkhoffSum T f n x at hx
    push Not at hx
    exact hx


variable [IsProbabilityMeasure m]

private lemma upper (he : Ergodic T m) {f : X → ℝ} (hf : Measurable f)
    (hi : Integrable f m) :
    ∀ᵐ x ∂m, ∀ b : ℝ, (∫ z, f z ∂m) < b →
      ∀ᶠ n : ℕ in atTop, birkhoffSum T f n x / (n:ℝ) < b := by
  let a := ∫ z, f z ∂m
  let u (k : ℕ) := a + 1/((k:ℝ)+1)
  have hk (k : ℕ) : ∀ᵐ x ∂m, ∃ K : ℕ, ∀ n : ℕ,
      birkhoffSum T (fun x => f x - u k) n x ≤ (K:ℝ) := by
    refine bounded he (hf.sub measurable_const) (hi.sub (integrable_const _)) ?_
    rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
    change a - (a + 1/((k:ℝ)+1)) < 0
    exact sub_neg.mpr (lt_add_of_pos_right _ (by positivity))
  filter_upwards [ae_all_iff.mpr hk] with x hx
  intro b hb
  obtain ⟨k,hk'⟩ := exists_nat_one_div_lt (sub_pos.mpr hb)
  have hub : u k < b := by unfold u a; linarith
  obtain ⟨K,hK⟩ := hx k
  have ht : Tendsto (fun n : ℕ => (K:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, ht.eventually (gt_mem_nhds (sub_pos.mpr hub))] with n hn hkn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hb' := hK n
  simp only [birkhoffSum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hb'
  apply (div_lt_iff₀ hp).mpr
  have hk'' := (div_lt_iff₀ hp).mp hkn
  unfold birkhoffSum
  nlinarith

/-- Pointwise genericity for a measurable integrable real observable. -/
theorem pointwise (he : Ergodic T m) {f : X → ℝ} (hf : Measurable f)
    (hi : Integrable f m) :
    ∀ᵐ x ∂m, Tendsto (fun n : ℕ => birkhoffSum T f n x / (n:ℝ))
      atTop (𝓝 (∫ z, f z ∂m)) := by
  filter_upwards [upper he hf hi,upper he hf.neg hi.neg] with x hu hl
  refine tendsto_order.mpr ⟨?_,hu⟩
  intro b hb
  have hn : (∫ z, -f z ∂m) < -b := by rw [integral_neg]; exact neg_lt_neg hb
  filter_upwards [hl (-b) hn] with n hh
  simpa only [birkhoffSum,Pi.neg_apply,sum_neg_distrib,neg_div,neg_lt_neg_iff] using hh


open TopologicalSpace

private lemma clopen_generic {A : Set ℕ} {μ : ProbabilityMeasure Symbolic}
    (he : Ergodic symbolicShift (μ : Measure Symbolic))
    (hs : ∀ᵐ z ∂(μ : Measure Symbolic), ∀ k : ℕ,
      z ∈ closure (Set.range fun n => symbolicOrbit A (n+k))) :
    ∃ y : Symbolic,
      (∀ k : ℕ, y ∈ closure (Set.range fun n => symbolicOrbit A (n+k))) ∧
      ∀ C : Set Symbolic, IsClopen C → Tendsto (fun n : ℕ =>
        (∑ j ∈ range n, if symbolicShift^[j] y ∈ C then (1:ℝ) else 0) / (n:ℝ))
          atTop (𝓝 ((μ : Measure Symbolic).real C)) := by
  have _ : Countable (Clopens Symbolic) :=
    Clopens.countable_iff_secondCountable.mpr inferInstance
  have hg (C : Clopens Symbolic) :
      ∀ᵐ y ∂(μ : Measure Symbolic), Tendsto (fun n : ℕ =>
        (∑ j ∈ range n, if symbolicShift^[j] y ∈ (C : Set Symbolic) then (1:ℝ) else 0) / (n:ℝ))
          atTop (𝓝 ((μ : Measure Symbolic).real C)) := by
    have hm := C.isClopen.isClosed.measurableSet
    have hf : Measurable ((C:Set Symbolic).indicator (fun _ => (1:ℝ))) :=
      measurable_const.indicator hm
    have hi : Integrable ((C:Set Symbolic).indicator (fun _ => (1:ℝ))) (μ : Measure Symbolic) :=
      (integrable_const _).indicator hm
    have h := pointwise he hf hi
    rw [integral_indicator_const _ hm, smul_eq_mul, mul_one] at h
    simpa only [birkhoffSum,Set.indicator_apply] using h
  obtain ⟨x,hx,hg'⟩ := (hs.and (ae_all_iff.mpr hg)).exists
  exact ⟨x,hx,fun C hC => hg' ⟨C,hC⟩⟩

private lemma match_segments {A : Set ℕ} {y : Symbolic}
    (hy : ∀ k : ℕ, y ∈ closure (Set.range fun n => symbolicOrbit A (n+k))) :
    ∃ l : ℕ → ℕ, (∀ N, N ≤ l N) ∧ ∀ C : Set Symbolic, IsClopen C →
      ∀ᶠ N : ℕ in atTop, ∀ j ∈ range N.factorial,
        symbolicOrbit A (l N+1+j) ∈ C ↔ symbolicShift^[j] y ∈ C := by
  have _ : Countable (Clopens Symbolic) :=
    Clopens.countable_iff_secondCountable.mpr inferInstance
  obtain ⟨c,hc⟩ := exists_surjective_nat (Clopens Symbolic)
  let E (i j : ℕ) : Set Symbolic := (symbolicShift^[j]) ⁻¹' (c i : Set Symbolic)
  let U (i j : ℕ) : Set Symbolic := if y ∈ E i j then E i j else (E i j)ᶜ
  have hU (i j : ℕ) : IsOpen (U i j) := by
    have h : IsClopen (E i j) := (c i).isClopen.preimage (symbolicShift.continuous.iterate _)
    unfold U
    split
    · exact h.isOpen
    · exact h.isClosed.isOpen_compl
  let V (N : ℕ) := ⋂ i ∈ range N, ⋂ j ∈ range N.factorial, U i j
  have pick (N : ℕ) : ∃ m : ℕ, symbolicOrbit A (m+(N+1)) ∈ V N := by
    have hop : IsOpen (V N) :=
      isOpen_biInter_finset fun _ _ => isOpen_biInter_finset fun _ _ => hU _ _
    have hmem : y ∈ V N := by
      refine Set.mem_iInter₂.mpr fun i _ => Set.mem_iInter₂.mpr fun j _ => ?_
      unfold U
      split <;> assumption
    obtain ⟨_,hz,m,rfl⟩ := mem_closure_iff.mp (hy (N+1)) (V N) hop hmem
    exact ⟨m,hz⟩
  choose m hm using pick
  refine ⟨fun N => m N + N, fun _ => Nat.le_add_left _ _, ?_⟩
  intro C hC
  obtain ⟨i,hi⟩ := hc ⟨C,hC⟩
  filter_upwards [eventually_ge_atTop (i+1)] with N hn
  intro j hj
  have hseg : symbolicOrbit A (m N + (N+1)) ∈ U i j :=
    Set.mem_iInter₂.mp (Set.mem_iInter₂.mp (hm N) i (mem_range.mpr hn)) j hj
  have happ (n a : ℕ) : symbolicShift^[a] (symbolicOrbit A n) = symbolicOrbit A (n+a) := by
    induction a with
    | zero => simp
    | succ a ih => rw [Function.iterate_succ_apply',ih,symbolic_next,Nat.add_assoc]
  unfold U E at hseg
  simp only [Set.mem_preimage,hi] at hseg
  rw [Nat.add_assoc (m N) N 1, ← happ]
  split at hseg
  · exact iff_of_true hseg (by assumption)
  · exact iff_of_false hseg (by assumption)


private lemma choose_windows {A : Set ℕ} {μ : ProbabilityMeasure Symbolic}
    (he : Ergodic symbolicShift (μ : Measure Symbolic))
    (hs : ∀ᵐ z ∂(μ : Measure Symbolic), ∀ k : ℕ,
      z ∈ closure (Set.range fun n => symbolicOrbit A (n+k))) :
    ∃ l : ℕ → ℕ, (∀ N, N ≤ l N) ∧ ∀ C : Set Symbolic, IsClopen C →
      Tendsto (fun N => (∑ n ∈ Ioc (l N) (l N+N.factorial),
        if symbolicOrbit A n ∈ C then (1:ℝ) else 0) / (N.factorial:ℝ))
        atTop (𝓝 ((μ : Measure Symbolic).real C)) := by
  obtain ⟨y,hy,ht⟩ := clopen_generic he hs
  obtain ⟨l,hl,hm⟩ := match_segments hy
  refine ⟨l,hl,fun C hC => ?_⟩
  have hf : Tendsto Nat.factorial atTop atTop :=
    tendsto_atTop_mono Nat.self_le_factorial tendsto_id
  refine ((ht C hC).comp hf).congr' ?_
  filter_upwards [hm C hC] with N hn
  have hi : Ioc (l N) (l N+N.factorial) = Ico (l N+1) (l N+N.factorial+1) := by
    ext k; simp
  rw [hi,sum_Ico_eq_sum_range,show l N+N.factorial+1-(l N+1) = N.factorial by omega]
  change (∑ j ∈ range N.factorial, if symbolicShift^[j] y ∈ C then (1:ℝ) else 0) / _ = _
  congr 1
  apply sum_congr rfl
  intro j hj
  simp only [hn j hj]


/-- The average on multiples of v is read exactly by intersecting
the tested clopen set with the v-th clock event. -/
lemma multiples_sum (A : Set ℕ) (l r : ℕ) {v : ℕ} (hv : 0 < v) (C : Set Symbolic) :
    (∑ n ∈ Ioc (l/v) (r/v), if symbolicOrbit A (v*n) ∈ C then (1:ℝ) else 0) =
    ∑ n ∈ Ioc l r, if symbolicOrbit A n ∈ clock v ∩ C then (1:ℝ) else 0 := by
  have hclock (n : ℕ) : symbolicOrbit A n ∈ clock v ↔ v ∣ n := by
    have hv' : ((v-1:ℕ) : ℤ)+1 = v := by omega
    simp [symbolicOrbit,clock,hv',Int.natCast_dvd_natCast]
  have he : (∑ n ∈ (Ioc l r).filter (fun k => v ∣ k),
      if symbolicOrbit A n ∈ C then (1:ℝ) else 0) =
      ∑ n ∈ Ioc l r, if symbolicOrbit A n ∈ clock v ∩ C then (1:ℝ) else 0 := by
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    simp only [Set.mem_inter_iff,hclock]
    by_cases hn : v ∣ n <;> simp [hn]
  rw [← he]
  refine sum_bij (fun j _ => v*j) ?_ ?_ ?_ (by intros; rfl)
  · intro n hn
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,dvd_mul_right _ _⟩
    · rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hv).mp h₁
    · rw [mul_comm]; exact (Nat.le_div_iff_mul_le hv).mp h₂
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hv h
  · intro j hj
    obtain ⟨hj',n,rfl⟩ := mem_filter.mp hj
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hj'
    refine ⟨n,mem_Ioc.mpr ⟨?_,?_⟩,rfl⟩
    · exact (Nat.div_lt_iff_lt_mul hv).mpr (by rwa [mul_comm])
    · exact (Nat.le_div_iff_mul_le hv).mpr (by rwa [mul_comm])

private lemma aligned {N v : ℕ} (hv : 0 < v) (hN : v ≤ N) (l : ℕ) :
    (l+N.factorial)/v - l/v = N.factorial/v := by
  have hd := Nat.dvd_factorial hv hN
  have hh := Nat.add_mul_div_left l (N.factorial/v) hv
  rw [Nat.mul_div_cancel' hd] at hh
  rw [hh, Nat.add_sub_cancel_left]

private lemma multiple_limit {A : Set ℕ} {μ : ProbabilityMeasure Symbolic} {l : ℕ → ℕ}
    (ht : ∀ C : Set Symbolic, IsClopen C →
      Tendsto (fun N => (∑ n ∈ Ioc (l N) (l N+N.factorial),
        if symbolicOrbit A n ∈ C then (1:ℝ) else 0) / (N.factorial:ℝ))
        atTop (𝓝 ((μ : Measure Symbolic).real C))) {v : ℕ} (hv : 0 < v) :
    Tendsto (fun N => (l N+N.factorial)/v - l N/v) atTop atTop ∧
    ∀ C : Set Symbolic, IsClopen C →
      Tendsto (fun N => (∑ n ∈ Ioc (l N/v) ((l N+N.factorial)/v),
        if symbolicOrbit A (v*n) ∈ C then (1:ℝ) else 0) /
          ((Ioc (l N/v) ((l N+N.factorial)/v)).card : ℝ))
        atTop (𝓝 ((v:ℝ) * (μ : Measure Symbolic).real (clock v ∩ C))) := by
  constructor
  · apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop v,eventually_ge_atTop (k*v)] with N hN hk
    rw [aligned hv hN]
    exact (Nat.le_div_iff_mul_le hv).mpr (hk.trans (Nat.self_le_factorial N))
  intro C hC
  have h := (ht _ ((clock_clopen v).inter hC)).const_mul (v:ℝ)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop v] with N hN
  rw [multiples_sum A _ _ hv, Nat.card_Ioc, aligned hv hN]
  have hp : 0 < (v:ℝ) := by exact_mod_cast hv
  have hq : (N.factorial : ℝ) = v * ((N.factorial/v:ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_factorial hv hN)).symm
  rw [hq, ← mul_div_assoc, mul_div_mul_left _ _ hp.ne']
  congr 1
  apply sum_congr rfl
  intro n _
  split_ifs <;> rfl

end Generic


/-- The same sequence of intervals works for every positive modulus and
every clopen event. The interval lengths are factorials, and the left
endpoints tend to infinity. -/
theorem symbolic_generic_multiples (A : Set ℕ) (μ : ProbabilityMeasure Symbolic)
    (he : Ergodic symbolicShift (μ : Measure Symbolic))
    (hs : ∀ᵐ z ∂(μ : Measure Symbolic), ∀ k : ℕ,
      z ∈ closure (Set.range fun n => symbolicOrbit A (n+k))) :
    ∃ l r : ℕ → ℕ, Tendsto l atTop atTop ∧ (∀ N, r N = l N + N.factorial) ∧
      Tendsto (fun N => r N - l N) atTop atTop ∧
      (∀ C : Set Symbolic, IsClopen C →
        Tendsto (fun N => (∑ n ∈ Ioc (l N) (r N),
          if symbolicOrbit A n ∈ C then (1:ℝ) else 0) / ((Ioc (l N) (r N)).card : ℝ))
          atTop (𝓝 ((μ : Measure Symbolic).real C))) ∧
      ∀ v : ℕ, 0 < v → Tendsto (fun N => r N/v - l N/v) atTop atTop ∧
        ∀ C : Set Symbolic, IsClopen C →
          Tendsto (fun N => (∑ n ∈ Ioc (l N/v) (r N/v),
            if symbolicOrbit A (v*n) ∈ C then (1:ℝ) else 0) /
              ((Ioc (l N/v) (r N/v)).card : ℝ))
            atTop (𝓝 ((v:ℝ) * (μ : Measure Symbolic).real (clock v ∩ C))) := by
  obtain ⟨l,hl,ht⟩ := Generic.choose_windows he hs
  refine ⟨l,fun N => l N+N.factorial,tendsto_atTop_mono hl tendsto_id,fun _ => rfl,
    ?_,?_,fun v hv => Generic.multiple_limit ht hv⟩
  · simp only [Nat.add_sub_cancel_left]
    exact tendsto_atTop_mono Nat.self_le_factorial tendsto_id
  · simpa only [Nat.card_Ioc,Nat.add_sub_cancel_left] using ht

/-- The original symbolic point is generic along a sequence of intervals. -/
theorem symbolic_generic (A : Set ℕ) (μ : ProbabilityMeasure Symbolic)
    (he : Ergodic symbolicShift (μ : Measure Symbolic))
    (hs : ∀ᵐ z ∂(μ : Measure Symbolic), ∀ k : ℕ,
      z ∈ closure (Set.range fun n => symbolicOrbit A (n+k))) :
    ∃ l r : ℕ → ℕ, Tendsto (fun N => r N - l N) atTop atTop ∧
      ∀ C : Set Symbolic, IsClopen C →
        Tendsto (fun N => (∑ n ∈ Ioc (l N) (r N),
          if symbolicOrbit A n ∈ C then (1:ℝ) else 0) / ((Ioc (l N) (r N)).card : ℝ))
          atTop (𝓝 ((μ : Measure Symbolic).real C)) := by
  obtain ⟨l,r,_,_,ht,hc,_⟩ := symbolic_generic_multiples A μ he hs
  exact ⟨l,r,ht,hc⟩

end
end BLMS

/-! ## Return sets -/

namespace Weighted
open Filter MeasureTheory Finset
open scoped Topology
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}

/-- Joint return set, with the first factor at time zero. Speeds index the
remaining factors. -/
def returns (T : Ω → Ω) (s : Fin r → ℕ) (C : Set Ω) (m : ℕ) : Set Ω :=
  {x | x ∈ C ∧ ∀ i, T^[s i * m] x ∈ C}

end
end Weighted

/-! ## Interval recurrence statement -/

namespace Weighted
open MeasureTheory Finset Filter

def MultipleRecurrence : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X),
  MeasurePreserving T μ μ → ∀ (r : ℕ) (s : Fin r → ℕ), (∀ i, 0 < s i) →
  ∀ a b : ℕ → ℕ, Tendsto (fun N => b N - a N) atTop atTop →
  ∀ C : Set X, MeasurableSet C → 0 < μ C → ∃ η : ℝ, 0 < η ∧
    ∀ᶠ N in atTop, η * ((Ioc (a N) (b N)).card : ℝ) ≤
      ∑ m ∈ Ioc (a N) (b N), μ.real (returns T s C m)
end Weighted

/-! ## Recurrence -/

namespace Weighted
open Filter MeasureTheory Finset
open scoped Classical Topology

namespace Recurrence

/-- Failure of a uniform positive interval mean produces a common translate
on which all the prescribed tests are small. The translate is found in a
truncated interval, so no test crosses its upper endpoint. -/
private theorem shift_small (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n)
    {a b : ℕ → ℕ} (hdiv : Tendsto (fun N => b N - a N) atTop atTop)
    (hbad : ¬ ∃ η : ℝ, 0 < η ∧ ∀ᶠ N in atTop,
      η * ((Ioc (a N) (b N)).card : ℝ) ≤ ∑ m ∈ Ioc (a N) (b N), F m)
    {ε : ℝ} (hε : 0 < ε) {J : Type} [Fintype J] [Nonempty J] (w : J → ℕ) :
    ∃ m : ℕ, ∀ j, F (m + w j) < ε := by
  let D := univ.sup w
  let q := (Fintype.card J : ℝ)
  have hq : 0 < q := by
    unfold q
    exact_mod_cast Fintype.card_pos
  have hs := not_eventually.mp (show ¬ ∀ᶠ N in atTop,
      ε/(2*q) * ((Ioc (a N) (b N)).card : ℝ) ≤ ∑ m ∈ Ioc (a N) (b N), F m
    from fun h => hbad ⟨_, by positivity, h⟩)
  obtain ⟨N, hN, hlen⟩ :=
    (hs.and_eventually (hdiv.eventually (eventually_ge_atTop (2*D)))).exists
  let I := Ioc (a N) (b N)
  let K := Ioc (a N) (b N - D)
  have hlen' : (I.card : ℝ) ≤ 2 * K.card := by
    have hc : I.card ≤ 2 * K.card := by
      simp only [I, K, Nat.card_Ioc]
      omega
    exact_mod_cast hc
  have hbound (j : J) : ∑ m ∈ K, F (m+w j) ≤ ∑ m ∈ I, F m := by
    rw [← sum_image (f := F) (g := fun m => m+w j) (add_left_injective _).injOn]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => hF m)
    intro z hz
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hz
    have hj : w j ≤ D := le_sup (f := w) (mem_univ j)
    obtain ⟨hm₁, hm₂⟩ := mem_Ioc.mp hm
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  have hsum : (∑ m ∈ K, ∑ j, F (m+w j)) < ∑ _m ∈ K, ε := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _j : J, ∑ m ∈ I, F m := sum_le_sum (fun j _ => hbound j)
      _ = q * ∑ m ∈ I, F m := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ < q * (ε/(2*q) * (I.card : ℝ)) := mul_lt_mul_of_pos_left (not_le.mp hN) hq
      _ ≤ q * (ε/(2*q) * (2 * (K.card : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlen' (by positivity)) hq.le
      _ = ∑ _m ∈ K, ε := by rw [sum_const, nsmul_eq_mul]; field_simp
  obtain ⟨m, _, hm⟩ := exists_lt_of_sum_lt hsum
  exact ⟨m, fun j => lt_of_le_of_lt
    (single_le_sum (f := fun j => F (m+w j)) (fun _ _ => hF _) (mem_univ j)) hm⟩

private def step {k n : ℕ} (d : Fin n → ℕ) (v : Fin n → Option (Fin k)) : ℕ :=
  ∑ i, if v i = none then d i else 0

/-- Build a finite sequence all of whose nonempty subset sums have
small return measure. The option-valued words encode the subsets. -/
private theorem small_steps (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n)
    {a b : ℕ → ℕ} (hdiv : Tendsto (fun N => b N - a N) atTop atTop)
    (hbad : ¬ ∃ η : ℝ, 0 < η ∧ ∀ᶠ N in atTop,
      η * ((Ioc (a N) (b N)).card : ℝ) ≤ ∑ m ∈ Ioc (a N) (b N), F m)
    {ε : ℝ} (hε : 0 < ε) (k n : ℕ) :
    ∃ d : Fin n → ℕ, ∀ v : Fin n → Option (Fin k), (∃ i, v i = none) → F (step d v) < ε := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    rintro _ ⟨i, _⟩
    exact i.elim0
  | succ n ih =>
    obtain ⟨d, hd⟩ := ih
    obtain ⟨m, hm⟩ := shift_small F hF hdiv hbad hε (step (k := k) d)
    let d' : Fin (n+1) → ℕ := Fin.cons (α := fun _ => ℕ) m d
    refine ⟨d', fun v hv => ?_⟩
    let t := fun i : Fin n => v i.succ
    have he : step d' v = (if v 0 = none then m else 0) + step d t := by
      simp only [step, Fin.sum_univ_succ, d', Fin.cons_succ, Fin.cons_zero, t]
    rw [he]
    split
    · exact hm t
    · next h =>
        rw [zero_add]
        apply hd
        obtain ⟨i, hi⟩ := hv
        cases i using Fin.cases with
        | zero => exact (h hi).elim
        | succ i => exact ⟨i, hi⟩

/-- If every event indexed by a word has probability c and membership in
at least c/2 of the events implies membership in U, then P(U) ≥ c/2. -/
private theorem dense_mass {Ω W : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Fintype W] [Nonempty W]
    (E : W → Set Ω) (hE : ∀ w, MeasurableSet (E w))
    {c : ℝ} (hc : 0 < c) (he : ∀ w, μ.real (E w) = c)
    (U : Set Ω) (hU : MeasurableSet U)
    (hcov : ∀ x, c/2 * (Fintype.card W : ℝ) ≤
      ((univ.filter (fun w => x ∈ E w)).card : ℝ) → x ∈ U) :
    c/2 ≤ μ.real U := by
  let N := (Fintype.card W : ℝ)
  have hN : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos
  let g (w : W) : Ω → ℝ := (E w).indicator 1
  have hg (w : W) : Integrable (g w) μ := (integrable_const (1 : ℝ)).indicator (hE w)
  have ht : (fun x => ∑ w, g w x) ≤ᵐ[μ]
      fun x => c/2 * N + U.indicator (fun _ => N) x := by
    refine Eventually.of_forall fun x => ?_
    have hcount : ∑ w, g w x = ((univ.filter fun w => x ∈ E w).card : ℝ) := by
      simp only [g, Set.indicator_apply, Pi.one_apply, sum_boole]
    dsimp only
    rw [hcount]
    by_cases h : x ∈ U
    · rw [Set.indicator_of_mem h]
      have hu : ((univ.filter fun w => x ∈ E w).card : ℝ) ≤ N := by
        unfold N
        exact_mod_cast card_le_univ _
      exact hu.trans (le_add_of_nonneg_left (by positivity))
    · rw [Set.indicator_of_notMem h, add_zero]
      exact le_of_not_ge (fun h' => h (hcov x h'))
  have hint := integral_mono_ae (integrable_finsetSum _ fun w _ => hg w)
    ((integrable_const _).add ((integrable_const _).indicator hU)) ht
  simp only [Pi.add_apply] at hint
  rw [integral_finsetSum _ (fun w _ => hg w), integral_add (integrable_const _)
    ((integrable_const _).indicator hU), integral_const, probReal_univ, one_smul,
    integral_indicator_const _ hU, smul_eq_mul] at hint
  have hi (w : W) : ∫ x, g w x ∂μ = c := (integral_indicator_one (hE w)).trans (he w)
  simp_rw [hi] at hint
  rw [sum_const, card_univ, nsmul_eq_mul] at hint
  change N * c ≤ _ at hint
  apply le_of_mul_le_mul_right _ hN
  linarith

private def speed {r : ℕ} (s : Fin r → ℕ) : Fin (r+1) → ℕ :=
  Fin.cons (α := fun _ => ℕ) 0 s

private def time {r n : ℕ} (s : Fin r → ℕ) (d : Fin n → ℕ) (w : Fin n → Fin (r+1)) :=
  ∑ i, speed s (w i) * d i

private def base {r n : ℕ} (s : Fin r → ℕ) (d : Fin n → ℕ)
    (v : Fin n → Option (Fin (r+1))) :=
  time s d (fun i => (v i).getD 0)

private theorem time_line {r n : ℕ} (s : Fin r → ℕ) (d : Fin n → ℕ)
    (v : Fin n → Option (Fin (r+1))) (j : Fin r) :
    time s d (fun i => (v i).getD j.succ) = s j * step d v + base s d v := by
  unfold base time step
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases hv : v i with
  | none => simp [speed, hv]
  | some a => simp [hv]

private theorem word_recurrence {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {r n : ℕ} (s : Fin r → ℕ) {C : Set Ω} (hC : MeasurableSet C) (hc : 0 < μ.real C)
    (hline : ∀ A : Finset (Fin n → Fin (r+1)), μ.real C / 2 *
      (Fintype.card (Fin n → Fin (r+1)) : ℝ) ≤ (A.card : ℝ) →
        ∃ v : Fin n → Option (Fin (r+1)), (∃ i, v i = none) ∧
          ∀ a, (fun i => (v i).getD a) ∈ A)
    (d : Fin n → ℕ) :
    μ.real C / 2 ≤
      ∑ v ∈ univ.filter (fun v : Fin n → Option (Fin (r+1)) => ∃ i, v i = none),
        μ.real (returns T s C (step d v)) := by
  let L := univ.filter (fun v : Fin n → Option (Fin (r+1)) => ∃ i, v i = none)
  let E (w : Fin n → Fin (r+1)) := (T^[time s d w]) ⁻¹' C
  let R (v : Fin n → Option (Fin (r+1))) := returns T s C (step d v)
  let G (v : Fin n → Option (Fin (r+1))) := (T^[base s d v]) ⁻¹' R v
  have hR v : MeasurableSet (R v) := by
    unfold R returns
    rw [Set.ofPred_and, Set.ofPred_forall]
    exact hC.inter (MeasurableSet.iInter (fun i => hC.preimage (hT.iterate _).measurable))
  have hG v : MeasurableSet (G v) := (hR v).preimage (hT.iterate _).measurable
  let U := ⋃ v ∈ L, G v
  have hU : MeasurableSet U := MeasurableSet.iUnion fun v => MeasurableSet.iUnion fun _ => hG v
  have hcvr (x : Ω) (hx : μ.real C / 2 * (Fintype.card (Fin n → Fin (r+1)) : ℝ) ≤
      ((univ.filter (fun w => x ∈ E w)).card : ℝ)) : x ∈ U := by
    obtain ⟨v, hv, ha⟩ := hline _ hx
    refine Set.mem_iUnion₂.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩, ?_⟩
    have hx' (a : Fin (r+1)) :
        T^[time s d (fun i => (v i).getD a)] x ∈ C := (mem_filter.mp (ha a)).2
    refine ⟨hx' 0, fun j => ?_⟩
    have ht := hx' j.succ
    rw [time_line s d v j, Function.iterate_add_apply] at ht
    exact ht
  have hm := dense_mass μ E (fun _ => hC.preimage (hT.iterate _).measurable)
    hc (fun _ => (hT.iterate _).measureReal_preimage hC.nullMeasurableSet) U hU hcvr
  refine (hm.trans (measureReal_biUnion_finset_le L G)).trans_eq ?_
  exact sum_congr rfl fun v _ => (hT.iterate _).measureReal_preimage (hR v).nullMeasurableSet

end Recurrence

open Recurrence in
/-- Finite density Hales–Jewett implies the interval multiple recurrence
estimate for arbitrary positive speeds. No independence of the events is used. -/
theorem recurrence_of_dhj (h : DHJ) : MultipleRecurrence := by
  intro X _ μ _ T hT r s _ a b ht C hC hpos
  have hc : 0 < μ.real C := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  obtain ⟨n, hline⟩ := h (r+1) (by omega) (μ.real C/2) (by positivity)
  let L := univ.filter (fun v : Fin n → Option (Fin (r+1)) => ∃ i, v i = none)
  let ε := μ.real C/2 / ((L.card : ℝ)+1)
  have he : 0 < ε := by unfold ε; positivity
  let F (m : ℕ) := μ.real (returns T s C m)
  by_contra hbad
  obtain ⟨d, hd⟩ := small_steps F (fun _ => measureReal_nonneg) ht hbad he (r+1) n
  have h₁ : μ.real C/2 ≤ ∑ v ∈ L, F (step d v) :=
    word_recurrence μ hT s hC hc hline d
  have h₂ : (∑ v ∈ L, F (step d v)) ≤ ∑ _v ∈ L, ε :=
    sum_le_sum fun v hv => (hd v (mem_filter.mp hv).2).le
  rw [sum_const, nsmul_eq_mul] at h₂
  have h₃ : ((L.card : ℝ)+1) * ε = μ.real C/2 :=
    mul_div_cancel₀ _ (by positivity)
  linarith
end Weighted

namespace Weighted

/-- An interval lower bound, including intervals whose left endpoints vary. -/
theorem multiple_recurrence : MultipleRecurrence := recurrence_of_dhj density_hales_jewett

end Weighted

/-!
# Return to a product set under different powers

This interval version of the product recurrence theorem uses a common
multiple of the invariant speeds. It follows the argument of Kra, Moreira,
Richter and Robertson in Theorem 6.3 of *The density finite sums theorem*.
-/

namespace BLMS
open Filter MeasureTheory Finset
open scoped Classical
noncomputable section

variable {X : Type} {r : ℕ}

def step (T : X → X) (v : Fin r → ℕ) (z : Fin r → X) : Fin r → X :=
  fun i => T^[v i] (z i)

def box (U : Fin r → Set X) : Set (Fin r → X) := {z | ∀ i, z i ∈ U i}

theorem step_iterate (T : X → X) (v : Fin r → ℕ) (n : ℕ) (z : Fin r → X) (i : Fin r) :
    (step T v)^[n] z i = T^[v i * n] (z i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change T^[v i] ((step T v)^[n] z i) = _
    rw [ih,Nat.mul_succ,add_comm,Function.iterate_add_apply]

theorem step_measurable [MeasurableSpace X] {T : X → X} (hm : Measurable T)
    (v : Fin r → ℕ) : Measurable (step T v) :=
  Measurable.of_eval fun i => (hm.iterate (v i)).comp (measurable_pi_apply i)

theorem box_measurable [MeasurableSpace X] {U : Fin r → Set X}
    (hU : ∀ i, MeasurableSet (U i)) : MeasurableSet (box U) := by
  rw [box,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (hU i).preimage (measurable_pi_apply i)

private lemma shrink_interval (a b c : ℕ) (hc : 0 < c) :
    b - a ≤ (b/c - a/c)*c + c := by
  rw [Nat.mul_sub_right_distrib]
  have h₀ := Nat.div_mul_le_self a c
  have h₁ := Nat.lt_div_mul_add (a := b) hc
  omega

private lemma shrink_tendsto (a b : ℕ → ℕ) (c : ℕ) (hc : 0 < c)
    (hlen : Tendsto (fun N => b N - a N) atTop atTop) :
    Tendsto (fun N => b N / c - a N / c) atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [hlen.eventually (eventually_ge_atTop (m*c+c))] with N hN
  have h := hN.trans (shrink_interval _ _ _ hc)
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right h) hc

private lemma shrink_card (a b c : ℕ) (hc : 0 < c) (h : 2*c ≤ b-a) :
    ((Ioc a b).card : ℝ) ≤ (2*(c:ℝ)) * ((Ioc (a/c) (b/c)).card : ℝ) := by
  rw [Nat.card_Ioc, Nat.card_Ioc]
  have hh : b-a ≤ 2*c*(b/c-a/c) := by
    have := shrink_interval a b c hc
    rw [mul_assoc,mul_comm c (b/c-a/c)]
    omega
  exact_mod_cast hh

/-- For a positive-measure product set, invariance under the vector v
implies a positive lower bound for the average of returns along u. -/
theorem product_recurrence {X : Type} [MeasurableSpace X] {r : ℕ}
    (T : X → X) (_hm : Measurable T) (u v : Fin r → ℕ)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (μ : Measure (Fin r → X)) [IsProbabilityMeasure μ] (hμ : MeasurePreserving (step T v) μ μ)
    (a b : ℕ → ℕ) (hlen : Tendsto (fun N => b N - a N) atTop atTop)
    (U : Fin r → Set X) (hU : ∀ i, MeasurableSet (U i)) (hp : 0 < μ (box U)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ N in atTop, η * ((Ioc (a N) (b N)).card : ℝ) ≤
      ∑ n ∈ Ioc (a N) (b N), μ.real (box U ∩ (step T u)^[n] ⁻¹' (box U)) := by
  let c := ∏ i, v i
  have hc : 0 < c := prod_pos fun i _ => hv i
  have hd (i : Fin r) : v i ∣ c := dvd_prod_of_mem v (mem_univ i)
  let w := fun i => (c / v i) * u i
  have hw (i : Fin r) : 0 < w i :=
    Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hc (hd i)) (hv i)) (hu i)
  have hw' (i : Fin r) (m : ℕ) : v i * (w i * m) = u i * (m*c) := by
    unfold w
    rw [← mul_assoc, ← mul_assoc, Nat.mul_div_cancel' (hd i)]
    ring
  obtain ⟨η,hη,h⟩ := Weighted.multiple_recurrence μ (step T v) hμ r w hw
    (fun N => a N / c) (fun N => b N / c) (shrink_tendsto a b c hc hlen)
    (box U) (box_measurable hU) hp
  let F (n : ℕ) := μ.real (box U ∩ (step T u)^[n] ⁻¹' box U)
  have hsub (m : ℕ) :
      μ.real (Weighted.returns (step T v) w (box U) m) ≤ F (m*c) := by
    refine measureReal_mono ?_
    rintro z ⟨h₁,h₂⟩
    refine ⟨h₁,?_⟩
    intro i
    have hi := h₂ i i
    rw [step_iterate,hw'] at hi
    rw [step_iterate]
    exact hi
  refine ⟨η / (2*c),by positivity,?_⟩
  filter_upwards [h,hlen.eventually (eventually_ge_atTop (2*c))] with N hN hbig
  let D := Ioc (a N/c) (b N/c)
  have hD : D.image (fun m => m*c) ⊆ Ioc (a N) (b N) := by
    intro n hn
    obtain ⟨m,hm',rfl⟩ := mem_image.mp hn
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hm'
    exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hc).mp hl,(Nat.le_div_iff_mul_le hc).mp hr⟩
  calc
    _ ≤ η / (2*c) * (2*c * (D.card:ℝ)) :=
      mul_le_mul_of_nonneg_left (shrink_card _ _ _ hc hbig) (by positivity)
    _ = η * D.card := by field_simp
    _ ≤ ∑ m ∈ D, μ.real (Weighted.returns (step T v) w (box U) m) := hN
    _ ≤ ∑ m ∈ D, F (m*c) := sum_le_sum fun m _ => hsub m
    _ = ∑ n ∈ D.image (fun m => m*c), F n :=
      (sum_image (fun _ _ _ _ he => Nat.mul_right_cancel hc he)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hD fun _ _ _ => measureReal_nonneg

end
end BLMS

namespace BLMS
open Filter MeasureTheory Finset Topology
open scoped Classical
noncomputable section

variable {X : Type} [MeasurableSpace X] {r : ℕ}

/-- The positive lower bound for box recurrence extends to measurable
product weights with positive integral. -/
theorem weighted_product_recurrence (T : X → X) (hm : Measurable T)
    (u v : Fin r → ℕ) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (μ : Measure (Fin r → X)) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (step T v) μ μ)
    (a b : ℕ → ℕ) (hlen : Tendsto (fun N => b N - a N) atTop atTop)
    (g : Fin r → X → ℝ) (hg : ∀ i, Measurable (g i))
    (hg0 : ∀ i x, 0 ≤ g i x) (hg1 : ∀ i x, g i x ≤ 1)
    (hp : 0 < ∫ z, ∏ i, g i (z i) ∂μ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N in atTop, ε ≤
      (∑ n ∈ Ioc (a N) (b N), ∫ z, (∏ i, g i (z i)) * (∏ i, g i ((step T u)^[n] z i)) ∂μ)
        / ((Ioc (a N) (b N)).card : ℝ) := by
  let G : (Fin r → X) → ℝ := fun z => ∏ i, g i (z i)
  change 0 < ∫ z, G z ∂μ at hp
  have hG0 (z) : 0 ≤ G z := prod_nonneg (fun i _ => hg0 i _)
  have hG1 (z) : G z ≤ 1 := prod_le_one₀ (fun i _ => hg0 i _) (fun i _ => hg1 i _)
  have hG : Measurable G :=
    Finset.measurable_prod _ (fun i _ => (hg i).comp (measurable_pi_apply i))
  have hGi : Integrable G μ :=
    (integrable_const (1:ℝ)).mono' hG.aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_of_nonneg (hG0 z)]; exact hG1 z)
  let c := (∫ z, G z ∂μ) / 2
  have hc : 0 < c := half_pos hp
  let U (i : Fin r) := {x | c < g i x}
  have hU (i) : MeasurableSet (U i) := measurableSet_lt measurable_const (hg i)
  have hbox := box_measurable hU
  have hpos : 0 < μ (box U) := by
    by_contra! h
    have hle : ∀ᵐ z ∂μ, G z ≤ c := by
      apply ae_iff.mpr
      refine measure_mono_null ?_ (nonpos_iff_eq_zero.mp h)
      intro z hz i
      have hsub : G z ≤ ∏ j ∈ ({i} : Finset (Fin r)), g j (z j) :=
        prod_le_prod_of_subset_of_le_one₀ (subset_univ _) (fun j _ => hg0 j _)
          (fun j _ _ => hg1 j _)
      rw [prod_singleton] at hsub
      exact lt_of_lt_of_le (lt_of_not_ge hz) hsub
    have hi := integral_mono_ae hGi (integrable_const c) hle
    rw [integral_const, probReal_univ, one_smul] at hi
    dsimp [c] at hi
    linarith
  have low (z) (hz : z ∈ box U) : c^r ≤ G z := by
    have h := prod_le_prod₀ (s := univ) (f := fun _ : Fin r => c)
      (g := fun i => g i (z i)) (fun _ _ => hc.le) (fun i _ => le_of_lt (hz i))
    simpa [G] using h
  obtain ⟨η,hη,hav⟩ := product_recurrence T hm u v hu hv μ hμ a b hlen U hU hpos
  have hstep := step_measurable hm u
  let w := c^r * c^r
  have hw : 0 < w := by unfold w; positivity
  have lower (n : ℕ) :
      w * μ.real (box U ∩ (step T u)^[n] ⁻¹' box U) ≤
        ∫ z, G z * G ((step T u)^[n] z) ∂μ := by
    let B := box U ∩ (step T u)^[n] ⁻¹' box U
    have hB : MeasurableSet B := hbox.inter (hbox.preimage (hstep.iterate n))
    have hi : Integrable (fun z => G z * G ((step T u)^[n] z)) μ := by
      refine hGi.mono' (hG.mul (hG.comp (hstep.iterate n))).aestronglyMeasurable ?_
      exact .of_forall fun z => by
        rw [Real.norm_of_nonneg (mul_nonneg (hG0 z) (hG0 _))]
        exact mul_le_of_le_one_right (hG0 z) (hG1 _)
    rw [← integral_indicator_one hB, ← integral_const_mul]
    refine integral_mono (((integrable_const (1:ℝ)).indicator hB).const_mul w) hi ?_
    intro z
    change w * B.indicator (1 : (Fin r → X) → ℝ) z ≤ G z * G ((step T u)^[n] z)
    by_cases hz : z ∈ B
    · rw [Set.indicator_of_mem hz, Pi.one_apply, mul_one]
      exact mul_le_mul (low _ hz.1) (low _ hz.2) (by positivity) (hG0 z)
    · rw [Set.indicator_of_notMem hz, mul_zero]
      exact mul_nonneg (hG0 z) (hG0 _)
  refine ⟨w*η,mul_pos hw hη,?_⟩
  filter_upwards [hav, hlen.eventually (eventually_gt_atTop (0:ℕ))] with N hN hlen'
  have hcard : 0 < ((Ioc (a N) (b N)).card : ℝ) := by
    rw [Nat.card_Ioc]
    exact_mod_cast hlen'
  rw [le_div_iff₀ hcard, mul_assoc]
  apply (mul_le_mul_of_nonneg_left hN hw.le).trans
  rw [mul_sum]
  exact sum_le_sum fun n _ => lower n

end
end BLMS

/-!
# Recurrence for cylinders in the joining

Restrict to the finitely many coordinates occurring in the cylinder and
push the joining forward under this projection.
-/
namespace BLMS.Joining
open Filter Finset MeasureTheory Topology BLMS.Endpoint
open scoped Classical
noncomputable section

def cylinder (S : Finset ℕ) (U : ℕ → Set Symbolic) : Set Space :=
  {y | ∀ v ∈ S, y v ∈ U v}

def returned (u : ℕ → ℕ) (U : ℕ → Set Symbolic) (n : ℕ) (v : ℕ) : Set Symbolic :=
  symbolicShift^[u v * n] ⁻¹' U v

theorem cylinder_recurrence (J : ProbabilityMeasure Space)
    (hJ : MeasurePreserving shift (J : Measure Space) J)
    (S : Finset ℕ) (hS : ∀ v ∈ S, 0 < v) (u : ℕ → ℕ) (hu : ∀ v ∈ S, 0 < u v)
    (U : ℕ → Set Symbolic) (hU : ∀ v, IsClopen (U v))
    (hp : 0 < (J : Measure Space) (cylinder S U))
    (l r : ℕ → ℕ) (hlen : Tendsto (fun N => r N - l N) atTop atTop) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N in atTop, ε ≤
      (∑ n ∈ Ioc (l N) (r N), (J : Measure Space).real
        (cylinder S U ∩ cylinder S (returned u U n))) / ((Ioc (l N) (r N)).card : ℝ) := by
  let e : Fin S.card ≃ S := S.equivFin.symm
  let v (i : Fin S.card) := (e i).val
  let π (y : Space) (i : Fin S.card) := y (v i)
  let ν := J.map π
  have hπ : MeasurePreserving π (J : Measure Space) (ν : Measure (Fin S.card → Symbolic)) :=
    ⟨Measurable.of_eval (fun i => measurable_pi_apply (v i)), (ProbabilityMeasure.toMeasure_map J).symm⟩
  have hT : Measurable symbolicShift := symbolicShift.continuous.measurable
  have hv : MeasurePreserving (step symbolicShift v) (ν : Measure (Fin S.card → Symbolic)) ν :=
    hπ.of_semiconj hJ (fun y => rfl) (step_measurable hT v)
  have pull (W : ℕ → Set Symbolic) : π ⁻¹' box (W ∘ v) = cylinder S W := by
    ext y
    constructor
    · intro hy w hw
      obtain ⟨i,hi⟩ := e.surjective ⟨w,hw⟩
      have he : v i = w := congrArg Subtype.val hi
      rw [← he]
      exact hy i
    · intro hy i
      exact hy (v i) (e i).property
  have hm (i) : MeasurableSet ((U ∘ v) i) := (hU _).isOpen.measurableSet
  have hb := box_measurable hm
  have hp' : 0 < (ν : Measure (Fin S.card → Symbolic)) (box (U ∘ v)) := by
    rwa [← hπ.measure_preimage hb.nullMeasurableSet,pull]
  obtain ⟨ε,hε,hrec⟩ := product_recurrence symbolicShift hT (u ∘ v) v
    (fun i => hu _ (e i).property) (fun i => hS _ (e i).property)
    (ν : Measure (Fin S.card → Symbolic)) hv l r hlen (U ∘ v) hm hp'
  refine ⟨ε,hε,?_⟩
  filter_upwards [hrec, hlen.eventually (eventually_gt_atTop (0:ℕ))] with N hN hsize
  have hcard : 0 < ((Ioc (l N) (r N)).card : ℝ) := by
    rw [Nat.card_Ioc]
    exact_mod_cast hsize
  rw [le_div_iff₀ hcard]
  refine hN.trans (le_of_eq (sum_congr rfl fun n _ => ?_))
  have he : (step symbolicShift (u ∘ v))^[n] ⁻¹' box (U ∘ v) =
      box ((returned u U n) ∘ v) := by
    ext z
    simp only [Set.mem_preimage, box, Set.mem_ofPred_eq, step_iterate,
      Function.comp_apply, returned]
  have htest := hb.inter (hb.preimage ((step_measurable hT (u ∘ v)).iterate n))
  rw [← hπ.measureReal_preimage htest.nullMeasurableSet, Set.preimage_inter, pull, he, pull]

end
end BLMS.Joining

namespace BLMS.Joining
open Filter Finset MeasureTheory Topology Endpoint Realisation
open scoped Classical
noncomputable section

/-- Group the off-diagonal tests by their common speed. The speed is
b L! f/d, and each such speed contributes exactly one clopen set,
obtained by intersecting all observations of the corresponding ratio. -/
theorem group_ratios (A : Set ℕ) (L b t : ℕ) (hb : 0 < b) (K : ℕ → Sample) :
    let a := b*L.factorial
    ∃ (S : Finset ℕ) (U : ℕ → Set Symbolic) (E : ℕ → ℕ → Set Symbolic)
      (c : ℕ → ℕ → ℕ),
      S.card ≤ L*L ∧ (∀ v ∈ S, a < v) ∧ (∀ v, IsClopen (U v)) ∧
      (∀ f d, 0 < d → d < f → f ≤ L → d*c f d = a*(f-d)) ∧
      (∀ f d, 0 < d → d ≤ f → f ≤ L → IsClopen (E f d)) ∧
      (∀ f d, 0 < d → d ≤ f → f ≤ L → ∀ n : ℕ, 0 < n →
        symbolicShift^[n] (symbolicOrbit A 0) ∈ E f d → (K f d = true ↔ d*n + t ∈ A)) ∧
      (∀ y : Space, array L b t y = K → y a ∈ Realisation.diag L E ∧ y ∈ cylinder S U) ∧
      ∀ (n : ℕ) (y : Symbolic), y ∈ off L E symbolicShift c n ↔
        ∀ v ∈ S, symbolicShift^[(v-a)*n] y ∈ U v := by
  intro a
  let D := (Icc 1 L ×ˢ Icc 1 L).filter (fun z => z.2 < z.1)
  let speed (z : ℕ × ℕ) := b*z.1*(L.factorial/z.2)
  let S := D.image speed
  let E (f d : ℕ) : Set Symbolic := {x | x.1 (0,d,t) = K f d}
  let c (f d : ℕ) := speed (f,d) - a
  let fiber (v : ℕ) := D.filter (fun z => speed z = v)
  let U (v : ℕ) := ⋂ z ∈ fiber v, E z.1 z.2
  have hmem (f d : ℕ) : (f,d) ∈ D ↔ 0 < d ∧ d < f ∧ f ≤ L := by
    simp only [D,mem_filter,mem_product,mem_Icc]
    omega
  have ha : 0 < a := Nat.mul_pos hb (Nat.factorial_pos L)
  have hs (f d : ℕ) (hd : 0 < d) (hdL : d ≤ L) : d * speed (f,d) = a*f := by
    have hdiv := Nat.dvd_factorial hd hdL
    change d * (b*f*(L.factorial/d)) = b * L.factorial * f
    rw [mul_left_comm d, Nat.mul_div_cancel' hdiv]
    ring
  have hE (f d : ℕ) : IsClopen (E f d) :=
    (isClopen_discrete {K f d}).preimage (f := fun x : Symbolic => x.1 (0,d,t)) (by fun_prop)
  have hU (v : ℕ) : IsClopen (U v) :=
    ⟨isClosed_biInter fun _ _ => (hE _ _).isClosed,
      isOpen_biInter_finset fun _ _ => (hE _ _).isOpen⟩
  have hsize : S.card ≤ L*L := by
    refine card_image_le.trans ((card_filter_le _ _).trans ?_)
    simp [Nat.card_Icc]
  refine ⟨S,U,E,c,hsize,?_,hU,?_,fun _ _ _ _ _ => hE _ _,?_,?_,?_⟩
  · intro v hv
    obtain ⟨⟨f,d⟩,hz,rfl⟩ := mem_image.mp hv
    obtain ⟨hd,hdf,hf⟩ := (hmem f d).mp hz
    apply (Nat.mul_lt_mul_left hd).mp
    rw [hs f d hd (hdf.le.trans hf),mul_comm d]
    exact Nat.mul_lt_mul_of_pos_left hdf ha
  · intro f d hd hdf hf
    unfold c
    rw [Nat.mul_sub,hs f d hd (hdf.le.trans hf), Nat.mul_sub a, mul_comm d]
  · intro f d _ _ _ n _ hy
    rw [orbit_iterate,zero_add] at hy
    change (symbolicOrbit A n).1 (0,d,t) = K f d at hy
    have he : ((d:ℤ)*n+t).toNat = d*n+t := by
      rw [← Int.natCast_mul, ← Int.natCast_add, Int.toNat_natCast]
    rw [← hy]
    simp [symbolicOrbit,he]
  · intro y hy
    have read (f d : ℕ) (hd : 0 < d) (hdf : d ≤ f) (hf : f ≤ L) :
        y (speed (f,d)) ∈ E f d := by
      have hh := congrFun (congrFun hy f) d
      change (y (b*f*(L.factorial/d))).1 (0,d,t) = K f d
      simpa only [array,ite_eq_left hf,row,ite_eq_left (And.intro hd (hdf.trans hf))] using hh
    constructor
    · refine Set.mem_iInter₂.mpr fun f hf => ?_
      obtain ⟨hp,hl⟩ := mem_Icc.mp hf
      have h0 : speed (f,f) = a := Nat.mul_left_cancel hp
        ((hs f f hp hl).trans (mul_comm _ _))
      rw [← h0]
      exact read f f hp le_rfl hl
    · intro v _
      refine Set.mem_iInter₂.mpr ?_
      rintro ⟨f,d⟩ hz
      obtain ⟨hd,hdf,hf⟩ := (hmem f d).mp (mem_filter.mp hz).1
      rw [← (mem_filter.mp hz).2]
      exact read f d hd hdf.le hf
  · intro n y
    constructor
    · intro hy v _
      refine Set.mem_iInter₂.mpr ?_
      rintro ⟨f,d⟩ hz
      obtain ⟨hd,hdf,hf⟩ := (hmem f d).mp (mem_filter.mp hz).1
      rw [← (mem_filter.mp hz).2]
      exact Set.mem_iInter₂.mp (Set.mem_iInter₂.mp hy f
        (mem_Icc.mpr ⟨hd.trans hdf,hf⟩)) d (mem_Ico.mpr ⟨hd,hdf⟩)
    · intro hy
      refine Set.mem_iInter₂.mpr fun f hf => Set.mem_iInter₂.mpr fun d hd => ?_
      obtain ⟨hp,hdf⟩ := mem_Ico.mp hd
      have hz := (hmem f d).mpr ⟨hp,hdf,(mem_Icc.mp hf).2⟩
      exact Set.mem_iInter₂.mp (hy _ (mem_image_of_mem speed hz)) (f,d)
        (mem_filter.mpr ⟨hz,rfl⟩)

end
end BLMS.Joining


/-!
# From comparisons on finite cylinders to a single infinite set

For a set S of off-diagonal powers, restrict the joining to the
requested cylinder and project to the diagonal power a. This is the
finite measure used for the inductive construction.
-/

namespace BLMS.Joining
open Filter Finset MeasureTheory Topology Endpoint Realisation
open scoped Classical
noncomputable section

def anchor (J : ProbabilityMeasure Space) (a : ℕ) (S : Finset ℕ)
    (U : ℕ → Set Symbolic) : Measure Symbolic :=
  ((J : Measure Space).restrict (cylinder S U)).map (fun y => y a)

instance (J : ProbabilityMeasure Space) (a : ℕ) (S : Finset ℕ)
    (U : ℕ → Set Symbolic) : IsFiniteMeasure (anchor J a S U) := by
  unfold anchor
  infer_instance

def shifted (a : ℕ) (S : Finset ℕ) (U : ℕ → Set Symbolic) (n : ℕ) : Set Symbolic :=
  {z | ∀ v ∈ S, symbolicShift^[(v-a)*n] z ∈ U v}

def observed (A : Set ℕ) (J : ProbabilityMeasure Space) (a : ℕ) (S : Finset ℕ)
    (U : ℕ → Set Symbolic) (F : Set Symbolic) (l r : ℕ → ℕ) (N : ℕ) : ℝ :=
  mean (Ioc (l N) (r N)) (anchor J a S U)
    (fun n => symbolicShift^[a*n] (symbolicOrbit A 0)) (shifted a S U) F

def corr (J : ProbabilityMeasure Space) (a : ℕ) (S : Finset ℕ)
    (U : ℕ → Set Symbolic) (F : Set Symbolic) (l r : ℕ → ℕ) (N : ℕ) : ℝ :=
  let W := fun v => if v = a then F else U v
  let u := fun v => if v = a then a else v-a
  (∑ n ∈ Ioc (l N) (r N), (J : Measure Space).real
    (cylinder (insert a S) W ∩ cylinder (insert a S) (returned u W n))) /
      ((Ioc (l N) (r N)).card : ℝ)

def Tests (A : Set ℕ) (J : ProbabilityMeasure Space) (a : ℕ) (S : Finset ℕ)
    (U : ℕ → Set Symbolic) : Prop :=
  ∃ l r : ℕ → ℕ, Tendsto (fun N => r N - l N) atTop atTop ∧
    ∀ F : Set Symbolic, IsClopen F → 0 < anchor J a S U F →
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N in atTop, ε ≤ observed A J a S U F l r N


theorem tests_of_corr {A : Set ℕ} {J : ProbabilityMeasure Space} {a : ℕ}
    {S : Finset ℕ} {U : ℕ → Set Symbolic} {l r : ℕ → ℕ}
    (hJ : MeasurePreserving shift (J : Measure Space) J)
    (ha : 0 < a) (hS : ∀ v ∈ S, a < v) (hU : ∀ v, IsClopen (U v))
    (hlen : Tendsto (fun N => r N - l N) atTop atTop)
    (h : ∀ F : Set Symbolic, IsClopen F → Tendsto (fun N =>
      observed A J a S U F l r N - corr J a S U F l r N) atTop (𝓝 0)) :
    Tests A J a S U := by
  refine ⟨l,r,hlen,?_⟩
  intro F hF hp
  let W := fun v => if v = a then F else U v
  let u := fun v => if v = a then a else v-a
  have hW : ∀ v, IsClopen (W v) := by
    intro v
    unfold W
    split
    · exact hF
    · exact hU _
  have hS' (v) (hv : v ∈ insert a S) : 0 < v := by
    rcases mem_insert.mp hv with rfl|hv
    · exact ha
    · exact ha.trans (hS v hv)
  have hu (v) (hv : v ∈ insert a S) : 0 < u v := by
    unfold u
    split
    · exact ha
    · rename_i hv'
      exact Nat.sub_pos_of_lt (hS _ (mem_of_mem_insert_of_ne hv hv'))
  have hp' : 0 < (J : Measure Space) (cylinder (insert a S) W) := by
    have hm := hF.isClosed.measurableSet
    rw [anchor, Measure.map_apply (measurable_pi_apply a) hm,
      Measure.restrict_apply (hm.preimage (measurable_pi_apply a))] at hp
    refine hp.trans_le (measure_mono ?_)
    rintro y ⟨hy,hz⟩ v hv
    rcases mem_insert.mp hv with rfl|hv
    · simpa [W] using (show y v ∈ F from hy)
    · simpa [W,(hS _ hv).ne'] using hz v hv
  obtain ⟨ε,hε,hh⟩ := cylinder_recurrence J hJ _ hS' u hu W hW hp' l r hlen
  change ∀ᶠ N in atTop, ε ≤ corr J a S U F l r N at hh
  refine ⟨ε/2,half_pos hε,?_⟩
  filter_upwards [hh,(h F hF).eventually (lt_mem_nhds (show -(ε/2) < 0 by linarith))] with N hN hn
  linarith

/-- A product correlation model for one observed average. The powers
preserving the law and the powers used in the return need not agree. -/
def ProductModel (l r : ℕ → ℕ) (D : ℕ → ℝ) : Prop :=
  ∃ (Z : Type) (_ : MeasurableSpace Z) (k : ℕ) (T : Z → Z)
    (u v : Fin k → ℕ) (ξ : Measure (Fin k → Z)) (g : Fin k → Z → ℝ),
    Measurable T ∧ (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧
    IsProbabilityMeasure ξ ∧ MeasurePreserving (step T v) ξ ξ ∧
    (∀ i, Measurable (g i)) ∧ (∀ i z, 0 ≤ g i z) ∧ (∀ i z, g i z ≤ 1) ∧
    (0 < ∫ z, ∏ i, g i (z i) ∂ξ) ∧
    Tendsto (fun N => D N -
      (∑ n ∈ Ioc (l N) (r N), ∫ z, (∏ i, g i (z i)) *
        (∏ i, g i ((step T u)^[n] z i)) ∂ξ) / ((Ioc (l N) (r N)).card : ℝ))
      atTop (𝓝 0)

theorem ProductModel.positive {l r : ℕ → ℕ} {D : ℕ → ℝ} (h : ProductModel l r D)
    (hlen : Tendsto (fun N => r N - l N) atTop atTop) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N in atTop, ε ≤ D N := by
  obtain ⟨Z,m,k,T,u,v,ξ,g,hm,hu,hv,hξ,hi,hg,h0,h1,hp,ht⟩ := h
  obtain ⟨ε,hε,h⟩ := weighted_product_recurrence T hm u v hu hv ξ hi l r hlen g hg h0 h1 hp
  refine ⟨ε/2,half_pos hε,?_⟩
  filter_upwards [h,ht.eventually (lt_mem_nhds (show -(ε/2) < 0 by linarith))] with N hN hn
  linarith

theorem tests_of_product {A : Set ℕ} {J : ProbabilityMeasure Space} {a : ℕ}
    {S : Finset ℕ} {U : ℕ → Set Symbolic} {l r : ℕ → ℕ}
    (hlen : Tendsto (fun N => r N - l N) atTop atTop)
    (h : ∀ F : Set Symbolic, IsClopen F → 0 < anchor J a S U F →
      ProductModel l r (observed A J a S U F l r)) : Tests A J a S U :=
  ⟨l,r,hlen,fun F hF hp => (h F hF hp).positive hlen⟩

private theorem positive_fibre (J : ProbabilityMeasure Space) (L b t : ℕ) :
    ∀ᵐ y ∂(J : Measure Space), 0 < (J : Measure Space) {z | array L b t z = array L b t y} := by
  let : Fintype (Set.range (array L b t)) := (array_finite L b t).fintype
  have h : ∀ᵐ y ∂(J : Measure Space), ∀ k : Set.range (array L b t),
      array L b t y = k.val → 0 < (J : Measure Space) {z | array L b t z = k.val} := by
    apply ae_all_iff.mpr
    intro k
    by_cases hp : 0 < (J : Measure Space) {z | array L b t z = k.val}
    · exact .of_forall fun _ _ => hp
    · apply ae_iff.mpr
      refine measure_mono_null ?_ (nonpos_iff_eq_zero.mp (not_lt.mp hp))
      intro z hz
      exact of_not_not fun h => hz fun he => (h he).elim
  exact h.mono fun y hy => hy ⟨_,y,rfl⟩ rfl

/-- The tests are imposed on finite sets of powers strictly above a.
No test is required at zero speed. -/
theorem returns_of_tests (A : Set ℕ) (J : ProbabilityMeasure Space) (L b t : ℕ)
    (hb : 0 < b)
    (h : ∀ (S : Finset ℕ) (U : ℕ → Set Symbolic),
      S.card ≤ L*L → (∀ v ∈ S, b*L.factorial < v) → (∀ v, IsClopen (U v)) →
        Tests A J (b*L.factorial) S U) :
    ∀ᵐ y ∂(J : Measure Space), Nonempty (ReturnData A L t (array L b t y)) := by
  filter_upwards [positive_fibre J L b t] with y hy
  let a := b * L.factorial
  obtain ⟨S,U,E,c,hsize,hS,hU,hc,hE,hr,hm,ho⟩ := group_ratios A L b t hb (array L b t y)
  obtain ⟨l,r,hlen,ht⟩ := h S U hsize hS hU
  have hd : IsClopen (Realisation.diag L E) := by
    have h' (f) (hf : f ∈ Icc 1 L) := hE f f (mem_Icc.mp hf).1 le_rfl (mem_Icc.mp hf).2
    exact ⟨isClosed_biInter (fun i hi => (h' i hi).isClosed),
      isOpen_biInter_finset (fun i hi => (h' i hi).isOpen)⟩
  have hp : 0 < anchor J a S U (Realisation.diag L E) := by
    have hd' := hd.isClosed.measurableSet
    rw [anchor, Measure.map_apply (measurable_pi_apply a) hd',
      Measure.restrict_apply (hd'.preimage (measurable_pi_apply a))]
    exact hy.trans_le (measure_mono fun z hz => hm z hz)
  have he : off L E symbolicShift c = shifted a S U :=
    funext fun n => Set.ext (ho n)
  refine ⟨@ReturnData.mk _ _ _ _ Symbolic _ _ (anchor J a S U) _ symbolicShift
    symbolicShift.continuous (symbolicOrbit A 0) a (Nat.mul_pos hb (Nat.factorial_pos L))
    c hc E hE hr hp (fun N => Ioc (l N) (r N)) ?_ ?_⟩
  · simpa only [Nat.card_Ioc] using hlen
  · intro F hF hpos
    rw [he]
    refine ⟨observed A J a S U F l r,?_,ht F hF hpos⟩
    simp [observed]

/-- An analytic sufficient condition on a joining, stated without
ReturnData. In the factor argument the weights are conditional
probabilities. See models_of_factor for the construction. -/
def HasModels (A : Set ℕ) (J : ProbabilityMeasure Space) (a B : ℕ) : Prop :=
  ∀ (S : Finset ℕ) (U : ℕ → Set Symbolic), S.card ≤ B → (∀ v ∈ S, a < v) →
    (∀ v, IsClopen (U v)) → ∃ l r : ℕ → ℕ,
      Tendsto (fun N => r N - l N) atTop atTop ∧
      ∀ F : Set Symbolic, IsClopen F → 0 < anchor J a S U F →
        ProductModel l r (observed A J a S U F l r)

theorem joining_of_models
    (h : ∀ (A : Set ℕ) (μ : ProbabilityMeasure Symbolic),
      Ergodic symbolicShift (μ : Measure Symbolic) →
      (∀ᵐ z ∂(μ : Measure Symbolic), ∀ k : ℕ,
        z ∈ closure (Set.range fun n => symbolicOrbit A (n+k))) →
      ∀ L : ℕ, 0 < L → ∃ J : ProbabilityMeasure Space, Marginals J μ ∧
        MeasurePreserving shift (J : Measure Space) J ∧
        ∀ b : ℕ, 0 < b → HasModels A J (b*L.factorial) (L*L)) : JoiningHyp := by
  intro A μ he hs L hL
  obtain ⟨J,hm,hi,hc⟩ := h A μ he hs L hL
  refine ⟨J,hm,hi,?_⟩
  intro b hb t
  apply returns_of_tests A J L b t hb
  intro S U hsize hS hU
  obtain ⟨l,r,hlen,hp⟩ := hc b hb S U hsize hS hU
  exact tests_of_product hlen hp

end
end BLMS.Joining


/-!
# Existence of Banach logarithmic density

Split an interval of ratio R^k into k intervals of ratio R. The common
endpoints have nonnegative weight, so counting them twice gives an upper
bound. For a general ratio X, rounding up to the next power of R costs
at most one further interval. This identifies the limit with the infimum
of the normalized suprema over all integral ratios R ≥ 2.
-/

namespace BLMS
open Filter Topology Finset Endpoint
open scoped Classical
noncomputable section

namespace LogDensity

private lemma nonneg (A : Set ℕ) (l r : ℕ) : 0 ≤ blockMass A l r := by
  apply sum_nonneg
  intro n _
  split <;> positivity

private lemma right_mono (A : Set ℕ) {l r s : ℕ} (h : r ≤ s) :
    blockMass A l r ≤ blockMass A l s := by
  apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h)
  intro n _ _
  split <;> positivity

private lemma split_interval (A : Set ℕ) {l m r : ℕ} (hl : l ≤ m) (hr : m ≤ r) :
    blockMass A l r ≤ blockMass A l m + blockMass A m r := by
  have he : Icc l m ∪ Icc m r = Icc l r := by
    ext i; simp only [mem_union,mem_Icc]; omega
  unfold blockMass
  rw [← sum_union_inter,he]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by split <;> positivity)

private lemma log_pos {R : ℕ} (hR : 1 < R) : 0 < Real.log R :=
  Real.log_pos (by exact_mod_cast hR)

private lemma upper (A : Set ℕ) {M R : ℕ} (hM : 0 < M) (hR : 1 < R) :
    blockMass A M (M*R) / Real.log R ≤ 1 + 1 / Real.log R := by
  have h := (log_bounds hM (Nat.le_mul_of_pos_right M hR.le)).2
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at h
  apply (div_le_iff₀ (log_pos hR)).mpr
  rw [add_mul,div_mul_cancel₀ _ (log_pos hR).ne']
  refine le_trans (b := ∑ n ∈ Icc M (M*R), (n:ℝ)⁻¹) ?_ (by linarith)
  apply sum_le_sum
  intro n _
  split
  · exact le_rfl
  · positivity

lemma windows_upper (A : Set ℕ) {R : ℕ} (hR : 1 < R) :
    windows A R ≤ 1 + 1 / Real.log R :=
  ciSup_le fun M => upper A (Nat.succ_pos M) hR

lemma interval_le (A : Set ℕ) {M R : ℕ} (hM : 0 < M) (hR : 1 < R) :
    blockMass A M (M*R) ≤ windows A R * Real.log R := by
  have hb : BddAbove (Set.range (fun m : ℕ =>
      blockMass A (m+1) ((m+1)*R) / Real.log R)) :=
    ⟨1+1 / Real.log R, by
      rintro _ ⟨m,rfl⟩
      exact upper A (Nat.succ_pos m) hR⟩
  have h := le_ciSup hb (M-1)
  simp only [Nat.sub_add_cancel (show 1 ≤ M from hM)] at h
  exact (div_le_iff₀ (log_pos hR)).mp h

lemma windows_nonneg (A : Set ℕ) {R : ℕ} (hR : 1 < R) : 0 ≤ windows A R := by
  have h := (nonneg A _ _).trans (interval_le A (M := 1) (by decide) hR)
  exact nonneg_of_mul_nonneg_left h (log_pos hR)


/-- Subadditivity of the unnormalized suprema under multiplication of ratios. -/
lemma subadditive (A : Set ℕ) {R S : ℕ} (hR : 1 < R) (hS : 1 < S) :
    windows A (R*S) * Real.log (R*S:ℕ) ≤
      windows A R * Real.log R + windows A S * Real.log S := by
  have hp : 0 < Real.log (R*S:ℕ) :=
    log_pos (hR.trans_le (Nat.le_mul_of_pos_right R hS.le))
  apply (le_div_iff₀ hp).mp
  refine ciSup_le fun m => ?_
  apply div_le_div_of_nonneg_right _ hp.le
  have hm : 0 < m+1 := Nat.succ_pos _
  have hmr : 0 < (m+1)*R := Nat.mul_pos hm hR.le
  rw [← mul_assoc]
  exact (split_interval A (Nat.le_mul_of_pos_right _ hR.le)
    (Nat.le_mul_of_pos_right _ hS.le)).trans
    (add_le_add (interval_le A hm hR) (interval_le A hmr hS))

private lemma powers (A : Set ℕ) {M R : ℕ} (hM : 0 < M) (hR : 1 < R) (k : ℕ) :
    blockMass A M (M*R^(k+1)) ≤ windows A R * (((k:ℝ)+1)*Real.log R) := by
  induction k with
  | zero => simpa using interval_le A hM hR
  | succ k ih =>
    let c := M * R^(k+1)
    have hm : M ≤ c := Nat.le_mul_of_pos_right _ (Nat.pow_pos hR.le)
    have hc : 0 < c := hM.trans_le hm
    have hr : c ≤ c*R := Nat.le_mul_of_pos_right _ hR.le
    rw [pow_succ R (k+1), ← mul_assoc]
    refine ((split_interval A hm hr).trans (add_le_add ih (interval_le A hc hR))).trans ?_
    push_cast
    exact le_of_eq (by ring)

/-- Uniform comparison of two window ratios. -/
lemma compare (A : Set ℕ) {R X : ℕ} (hR : 1 < R) (hX : 1 < X) :
    windows A X ≤ windows A R + (windows A R * Real.log R) / Real.log X := by
  let k := Nat.log R X
  have hx : X ≤ R^(k+1) := (Nat.lt_pow_succ_log_self hR X).le
  have hsmall : R^k ≤ X := Nat.pow_log_le_self R (by omega)
  have hl : (k:ℝ) * Real.log R ≤ Real.log X := by
    rw [← Real.log_pow, ← Nat.cast_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hsmall)
  refine ciSup_le fun m => ?_
  apply (div_le_iff₀ (log_pos hX)).mpr
  rw [add_mul _ _ (Real.log X),div_mul_cancel₀ _ (log_pos hX).ne', ← mul_add]
  exact (right_mono A (Nat.mul_le_mul_left (m+1) hx)).trans
    ((powers A (Nat.succ_pos m) hR k).trans
      (mul_le_mul_of_nonneg_left (by linarith) (windows_nonneg A hR)))

private lemma log_growth : Tendsto (fun R : ℕ => Real.log R) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

end LogDensity

/-- Banach logarithmic density, with the supremum taken over all positive
integer starting points and the infimum over integral ratios ≥ 2. -/
def banachLogDensity (A : Set ℕ) : ℝ :=
  sInf (windows A '' Set.Ici 2)


theorem banachLogDensity_le (A : Set ℕ) {R : ℕ} (hR : 1 < R) :
    banachLogDensity A ≤ windows A R := by
  refine csInf_le ⟨0,?_⟩ ⟨R,hR,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  exact LogDensity.windows_nonneg A hx

/-- The defining limit exists for every set of natural numbers. -/
theorem hasDensity_banachLogDensity (A : Set ℕ) : HasDensity A (banachLogDensity A) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [eventually_ge_atTop 2] with R hR
    exact hb.trans_le (banachLogDensity_le A hR)
  · intro b hb
    have hs : (windows A '' Set.Ici 2).Nonempty := ⟨windows A 2,2,Set.mem_Ici.mpr le_rfl,rfl⟩
    obtain ⟨_,⟨R,hR,rfl⟩,hr⟩ := exists_lt_of_csInf_lt hs hb
    have ht : Tendsto (fun X : ℕ => windows A R * Real.log R / Real.log X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop LogDensity.log_growth
    have hh := ht.const_add (windows A R)
    rw [add_zero] at hh
    filter_upwards [eventually_ge_atTop 2, hh.eventually_lt_const hr] with X hX h
    exact (LogDensity.compare A hR hX).trans_lt h

theorem HasDensity.eq_banachLogDensity {A : Set ℕ} {δ : ℝ} (h : HasDensity A δ) :
    δ = banachLogDensity A := tendsto_nhds_unique h (hasDensity_banachLogDensity A)

theorem HasDensity.bounds {A : Set ℕ} {δ : ℝ} (h : HasDensity A δ) :
    0 ≤ δ ∧ δ ≤ 1 := by
  constructor
  · exact ge_of_tendsto h ((eventually_ge_atTop 2).mono fun _ hR =>
      LogDensity.windows_nonneg A hR)
  · have ht : Tendsto (fun R : ℕ => 1 / Real.log R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop LogDensity.log_growth
    have hu := ht.const_add 1
    rw [add_zero] at hu
    exact le_of_tendsto_of_tendsto h hu ((eventually_ge_atTop 2).mono fun _ hR =>
      LogDensity.windows_upper A hR)

theorem banachLogDensity_bounds (A : Set ℕ) :
    0 ≤ banachLogDensity A ∧ banachLogDensity A ≤ 1 :=
  (hasDensity_banachLogDensity A).bounds

theorem exists_density (A : Set ℕ) : ∃ δ : ℝ, HasDensity A δ ∧ 0 ≤ δ ∧ δ ≤ 1 :=
  ⟨banachLogDensity A, hasDensity_banachLogDensity A, banachLogDensity_bounds A⟩


end
end BLMS


/-!
# A change of variables for a uniquely ergodic action

We use two empirical measures, on a rectangle and on its image under
(n,j) ↦ (n+j,j). Along any subsequence of rectangles with both side
lengths tending to infinity, the first limit is invariant under S and T,
and the second under S and S ∘ T. Injectivity of S gives T-invariance
of the second. Both are supported on the original orbit closure.
-/
namespace BLMS.Shear
open Filter Finset MeasureTheory Topology
open scoped Classical ENNReal
noncomputable section

def box (a b J : ℕ) (φ : ℕ → ℕ → ℝ) : ℝ :=
  (∑ n ∈ Ioc a b, ∑ j ∈ range J, φ n j) / ((b-a : ℕ) * (J:ℝ))

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [SecondCountableTopology X] [TopologicalSpace.MetrizableSpace X]

def sample (z : ℕ → ℕ → X) {a b J : ℕ} (h : a < b) (hj : 0 < J) :
    ProbabilityMeasure X :=
  ⟨∑ p ∈ Ioc a b ×ˢ range J,
    ENNReal.ofReal (((b-a : ℕ) * (J:ℝ))⁻¹) • Measure.dirac (z p.1 p.2), by
    have hab : 0 < b-a := by omega
    constructor
    rw [sum_apply]
    simp only [smul_apply,smul_eq_mul,measure_univ,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (by intros; positivity), sum_const,
      card_product, Nat.card_Ioc, card_range, nsmul_eq_mul, Nat.cast_mul,
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]⟩

omit [CompactSpace X] in
lemma sample_integral (z : ℕ → ℕ → X) {a b J : ℕ} (h : a < b) (hj : 0 < J)
    (f : X → ℝ) :
    (∫ y, f y ∂(sample z h hj : Measure X)) = box a b J (fun n j => f (z n j)) := by
  unfold sample box
  rw [ProbabilityMeasure.coe_mk, integral_finsetSum_measure, sum_product, sum_div]
  · refine sum_congr rfl fun n _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul, div_eq_mul_inv, mul_comm]
  · intro p _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma first_boundary {a b J : ℕ} (h : a < b) (hj : 0 < J)
    (φ : ℕ → ℕ → ℝ) {C : ℝ} (hc : ∀ i j, |φ i j| ≤ C) :
    |box a b J (fun n j => φ (n+1) j) - box a b J φ| ≤ 2*C/(b-a : ℕ) := by
  have hp : (0:ℝ) < (b-a : ℕ) := by exact_mod_cast (show 0 < b-a by omega)
  have e : (∑ n ∈ Ioc a b, ∑ j ∈ range J, φ (n+1) j) -
      (∑ n ∈ Ioc a b, ∑ j ∈ range J, φ n j) =
      ∑ j ∈ range J, (φ (b+1) j - φ (a+1) j) := by
    rw [← sum_sub_distrib, ← Icc_add_one_left_eq_Ioc, sum_Icc_sub (show a+1 ≤ b from h)
      (fun n => ∑ j ∈ range J, φ n j), sum_sub_distrib]
  have hden : (0:ℝ) < ((b-a:ℕ) * (J:ℝ)) := mul_pos hp (by positivity)
  unfold box
  rw [div_sub_div_same, e, abs_div, abs_of_pos hden, div_le_div_iff₀ hden hp]
  have hs := (abs_sum_le_sum_abs _ (range J)).trans
    (sum_le_card_nsmul (range J) (fun j => |φ (b+1) j - φ (a+1) j|) (2*C)
      (fun j _ => (abs_sub _ _).trans (by linarith only [hc (b+1) j,hc (a+1) j])))
  rw [card_range,nsmul_eq_mul] at hs
  exact (mul_le_mul_of_nonneg_right hs hp.le).trans_eq (by ring)

private lemma second_boundary {a b J : ℕ} (h : a < b) (hj : 0 < J)
    (φ : ℕ → ℕ → ℝ) {C : ℝ} (hc : ∀ i j, |φ i j| ≤ C) :
    |box a b J (fun n j => φ n (j+1)) - box a b J φ| ≤ 2*C/J := by
  have hp : (0:ℝ) < (b-a : ℕ) := by exact_mod_cast (show 0 < b-a by omega)
  have e : (∑ n ∈ Ioc a b, ∑ j ∈ range J, φ n (j+1)) -
      (∑ n ∈ Ioc a b, ∑ j ∈ range J, φ n j) =
      ∑ n ∈ Ioc a b, (φ n J - φ n 0) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [← sum_sub_distrib, sum_range_sub]
  have hden : (0:ℝ) < ((b-a:ℕ) * (J:ℝ)) := mul_pos hp (by positivity)
  unfold box
  rw [div_sub_div_same, e, abs_div, abs_of_pos hden, div_le_div_iff₀
    hden (by positivity)]
  have hs := (abs_sum_le_sum_abs _ (Ioc a b)).trans
    (sum_le_card_nsmul (Ioc a b) (fun n => |φ n J - φ n 0|) (2*C)
      (fun n _ => (abs_sub _ _).trans (by linarith only [hc n J,hc n 0])))
  rw [Nat.card_Ioc,nsmul_eq_mul] at hs
  exact (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg J)).trans_eq (by ring)

omit [CompactSpace X] in
lemma supported {a b J : ℕ → ℕ} (h : ∀ i, a i < b i) (hj : ∀ i, 0 < J i)
    {z : ℕ → ℕ → X} {μ : ProbabilityMeasure X}
    (hc : Tendsto (fun i => sample z (h i) (hj i)) atTop (𝓝 μ))
    {C : Set X} (hC : IsClosed C) (hz : ∀ n j, z n j ∈ C) :
    (μ : Measure X) Cᶜ = 0 := by
  have ht := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hc hC.isOpen_compl
  have hz' (i : ℕ) : (sample z (h i) (hj i) : Measure X) Cᶜ = 0 := by
    unfold sample
    simp only [ProbabilityMeasure.coe_mk, sum_apply, smul_apply, smul_eq_mul]
    apply sum_eq_zero
    intro p _
    have hnm : z p.1 p.2 ∉ Cᶜ := fun he => he (hz _ _)
    rw [Measure.dirac_apply,Set.indicator_of_notMem hnm,mul_zero]
  simp only [hz',liminf_const] at ht
  exact le_antisymm ht bot_le

omit [CompactSpace X] in
private lemma invariant {a b J : ℕ → ℕ} (h : ∀ i, a i < b i) (hj : ∀ i, 0 < J i)
    {z : ℕ → ℕ → X} {μ : ProbabilityMeasure X}
    (hc : Tendsto (fun i => sample z (h i) (hj i)) atTop (𝓝 μ))
    {U : X → X} (hu : Continuous U) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    (hbd : ∀ (f : BoundedContinuousFunction X ℝ) (i : ℕ),
      |box (a i) (b i) (J i) (fun n j => f (U (z n j))) -
       box (a i) (b i) (J i) (fun n j => f (z n j))| ≤ 2*‖f‖/L i) :
    MeasurePreserving U (μ : Measure X) μ := by
  let ν (i : ℕ) := sample z (h i) (hj i)
  have h₁ : Tendsto (fun i => (ν i).map U) atTop (𝓝 (μ.map U)) :=
    ((ProbabilityMeasure.continuous_map hu).tendsto μ).comp hc
  have h₂ : Tendsto (fun i => (ν i).map U) atTop (𝓝 μ) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_
    intro f
    have hf := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hc f
    have hdiff : Tendsto (fun i => (∫ y, f y ∂((ν i).map U : Measure X)) -
        ∫ y, f y ∂(ν i : Measure X)) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hlim : Tendsto (fun i => 2*‖f‖/L i) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hL)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ => norm_nonneg _) ?_
      intro i
      simp only [sub_zero,Real.norm_eq_abs,ProbabilityMeasure.toMeasure_map]
      rw [integral_map hu.measurable.aemeasurable f.continuous.aestronglyMeasurable]
      unfold ν
      rw [sample_integral,sample_integral]
      exact hbd f i
    simpa only [ν,sub_add_cancel,zero_add] using hdiff.add hf
  refine ⟨hu.measurable, ?_⟩
  rw [← ProbabilityMeasure.toMeasure_map, tendsto_nhds_unique h₁ h₂]

omit [CompactSpace X] in
lemma both {a b J : ℕ → ℕ} (h : ∀ i, a i < b i) (hj : ∀ i, 0 < J i)
    (hlen : Tendsto (fun i => b i - a i) atTop atTop) (hj' : Tendsto J atTop atTop)
    {z : ℕ → ℕ → X} {μ : ProbabilityMeasure X}
    (hc : Tendsto (fun i => sample z (h i) (hj i)) atTop (𝓝 μ))
    {S T : X → X} (hS : Continuous S) (hT : Continuous T)
    (hs : ∀ n j, S (z n j) = z (n+1) j) (ht : ∀ n j, T (z n j) = z n (j+1)) :
    MeasurePreserving S (μ : Measure X) μ ∧ MeasurePreserving T (μ : Measure X) μ := by
  constructor
  · refine invariant h hj hc hS hlen (fun f i => ?_)
    simp only [hs]
    exact first_boundary (h i) (hj i) (fun n j => f (z n j))
      (fun n j => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm (z n j))
  · refine invariant h hj hc hT hj' (fun f i => ?_)
    simp only [ht]
    exact second_boundary (h i) (hj i) (fun n j => f (z n j))
      (fun n j => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm (z n j))

/-- A persistent discrepancy between iterated limits is already visible
on a sequence of rectangles tending to infinity in both directions. -/
private lemma late_gap {a b : ℕ → ℕ}
    (hlen : Tendsto (fun i => b i - a i) atTop atTop)
    (F G : ℕ → ℕ → ℝ) {A B : ℕ → ℝ}
    (hA : ∀ i, Tendsto (F i) atTop (𝓝 (A i))) (hB : ∀ i, Tendsto (G i) atTop (𝓝 (B i)))
    (hbad : ¬ Tendsto (fun i => A i - B i) atTop (𝓝 0)) :
    ∃ (ε : ℝ) (N J : ℕ → ℕ), 0 < ε ∧ (∀ i, a (N i) < b (N i)) ∧ (∀ i, 0 < J i) ∧
      Tendsto (fun i => b (N i) - a (N i)) atTop atTop ∧ Tendsto J atTop atTop ∧
      ∀ i, ε < |F (N i) (J i) - G (N i) (J i)| := by
  rw [Metric.tendsto_atTop] at hbad
  push Not at hbad
  obtain ⟨ε,hε,hε'⟩ := hbad
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hlen.eventually (eventually_gt_atTop 0))
  have ex (i : ℕ) : ∃ n j, i ≤ n ∧ a n < b n ∧ i < j ∧ ε/2 < |F n j - G n j| := by
    obtain ⟨n,hn,he⟩ := hε' (max k i)
    rw [Real.dist_eq,sub_zero] at he
    have hn' : a n < b n := by
      have hh : 0 < b n - a n := hk n ((le_max_left k i).trans hn)
      omega
    have h₁ := ((hA n).sub (hB n)).abs
    obtain ⟨j,hj,hj'⟩ := ((eventually_gt_atTop i).and
      (h₁.eventually (lt_mem_nhds (show ε/2 < |A n-B n| by linarith)))).exists
    exact ⟨n,j,(le_max_right k i).trans hn,hn',hj,hj'⟩
  choose N J hn hl hj he using ex
  exact ⟨ε/2,N,J,by positivity,hl,fun i => (Nat.zero_le i).trans_lt (hj i),
    hlen.comp (tendsto_atTop_mono hn tendsto_id),
    tendsto_atTop_mono (fun i => (hj i).le) tendsto_id,he⟩

theorem change_variables {S T : X → X} (hS : Continuous S) (hT : Continuous T)
    (hcomm : Function.Commute S T) (hinj : Function.Injective S) (x : X)
    (huniq : ∀ μ ν : ProbabilityMeasure X,
      (μ : Measure X) (closure (Set.range (fun p : ℕ × ℕ => S^[p.1] (T^[p.2] x))))ᶜ = 0 →
      (ν : Measure X) (closure (Set.range (fun p : ℕ × ℕ => S^[p.1] (T^[p.2] x))))ᶜ = 0 →
      MeasurePreserving S (μ : Measure X) μ → MeasurePreserving T (μ : Measure X) μ →
      MeasurePreserving S (ν : Measure X) ν → MeasurePreserving T (ν : Measure X) ν → μ = ν)
    {f : X → ℝ} (hf : Continuous f) {a b : ℕ → ℕ}
    (hlen : Tendsto (fun N => b N - a N) atTop atTop) {A B : ℕ → ℝ}
    (hA : ∀ N, Tendsto (fun J => box (a N) (b N) J
      (fun n j => f (S^[n] (T^[j] x)))) atTop (𝓝 (A N)))
    (hB : ∀ N, Tendsto (fun J => box (a N) (b N) J
      (fun n j => f (S^[n+j] (T^[j] x)))) atTop (𝓝 (B N))) :
    Tendsto (fun N => A N - B N) atTop (𝓝 0) := by
  let z (n j : ℕ) := S^[n] (T^[j] x)
  let w (n j : ℕ) := S^[n+j] (T^[j] x)
  by_contra hbad
  obtain ⟨ε,N,J,hε,h,hj,hl,hj',hg⟩ := late_gap hlen
    (fun i r => box (a i) (b i) r (fun n j => f (z n j)))
    (fun i r => box (a i) (b i) r (fun n j => f (w n j))) hA hB hbad
  obtain ⟨⟨μ,ν⟩,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq
    (fun i => (sample z (h i) (hj i), sample w (h i) (hj i)))
  have hμ : Tendsto (fun i => sample z (h (φ i)) (hj (φ i))) atTop (𝓝 μ) := (continuous_fst.tendsto _).comp ht
  have hν : Tendsto (fun i => sample w (h (φ i)) (hj (φ i))) atTop (𝓝 ν) := (continuous_snd.tendsto _).comp ht
  have h₁ := hl.comp hφ.tendsto_atTop
  have h₂ := hj'.comp hφ.tendsto_atTop
  obtain ⟨hs,ht⟩ := both (fun i => h (φ i)) (fun i => hj (φ i)) h₁ h₂ hμ hS hT
    (fun n j => (Function.iterate_succ_apply' S n _).symm)
    (fun n j => by
      unfold z
      rw [Function.iterate_succ_apply' T j]
      exact (hcomm.iterate_left n).symm _)
  obtain ⟨hs',hst⟩ := both (fun i => h (φ i)) (fun i => hj (φ i)) h₁ h₂ hν hS (hS.comp hT)
    (fun n j => by
      unfold w
      rw [show n+1+j = n+j+1 by omega, Function.iterate_succ_apply' S])
    (fun n j => by
      unfold w
      rw [Function.comp_apply, ← Nat.add_assoc n j 1, Function.iterate_succ_apply' S,
        Function.iterate_succ_apply' T j, (hcomm.iterate_left (n+j)).symm _])
  have ht' : MeasurePreserving T (ν : Measure X) ν := by
    refine ⟨hT.measurable,(hS.isClosedEmbedding hinj).measurableEmbedding.map_injective ?_⟩
    rw [Measure.map_map hS.measurable hT.measurable,hst.map_eq,hs'.map_eq]
  have e : μ = ν := huniq μ ν
    (supported (fun i => h (φ i)) (fun i => hj (φ i)) hμ isClosed_closure
      (fun n j => subset_closure ⟨(n,j),rfl⟩))
    (supported (fun i => h (φ i)) (fun i => hj (φ i)) hν isClosed_closure
      (fun n j => subset_closure ⟨(n+j,j),rfl⟩))
    hs ht hs' ht'
  subst ν
  let F : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.mkOfCompact ⟨f,hf⟩
  have ha := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ F
  have hb := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν F
  have hz := (ha.sub hb).abs
  rw [sub_self,abs_zero] at hz
  obtain ⟨i,hi⟩ := (hz.eventually (gt_mem_nhds hε)).exists
  simp only [sample_integral] at hi
  exact (hg (φ i)).not_ge hi.le

end
end BLMS.Shear


/-!
# The continuous change of variables in Proposition 2.1

The first translation advances n, the second advances j. Their common
orbit records the three arguments of the continuous test functions.
Replacing n by n+j changes the last argument from the first orbit
coordinate to the corresponding coordinate of the joining.
-/

namespace BLMS.ContinuousComparison
open MeasureTheory Finset Filter Topology
open scoped Classical
noncomputable section

variable {Z : Type*} {r : ℕ}

/-- The anchor has speed a. All other speeds have the form a+cᵢ. -/
def speeds (a : ℕ) (c : Fin r → ℕ) : Fin (r+1) → ℕ :=
  Fin.cons a (fun i => a + c i)

def orbit (S : Z → Z) (a : ℕ) (c : Fin r → ℕ) (z : Z) (j : ℕ) : Fin (r+1) → Z :=
  fun i => S^[speeds a c i * j] z

abbrev Space (Z : Type*) (r : ℕ) := Z × (Fin (r+1) → Z) × (Fin r → Z)

def start (z : Z) : Space Z r := (z,fun _ => z,fun _ => z)

def first (S : Z → Z) (a : ℕ) (c : Fin r → ℕ) (w : Space Z r) : Space Z r :=
  (S^[a] w.1, w.2.1, fun i => S^[c i] (w.2.2 i))

def second (S : Z → Z) (a : ℕ) (c : Fin r → ℕ) (w : Space Z r) : Space Z r :=
  (w.1, fun i => S^[speeds a c i] (w.2.1 i), fun i => S^[a] (w.2.2 i))

private lemma first_injective {S : Z → Z} (hs : Function.Injective S)
    (a : ℕ) (c : Fin r → ℕ) : Function.Injective (first S a c) := by
  rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ h
  simp only [first,Prod.mk.injEq] at h
  exact Prod.ext (hs.iterate _ h.1) (Prod.ext h.2.1
    (funext fun i => hs.iterate _ (congrFun h.2.2 i)))

private lemma comm (S : Z → Z) (a : ℕ) (c : Fin r → ℕ) :
    Function.Commute (first S a c) (second S a c) :=
  fun w => Prod.ext rfl (Prod.ext rfl
    (funext fun i => (Function.Commute.refl S).iterate_iterate (c i) a (w.2.2 i)))

private lemma iter_first (S : Z → Z) (a : ℕ) (c : Fin r → ℕ) (w : Space Z r) (n : ℕ) :
    (first S a c)^[n] w = (S^[a*n] w.1, w.2.1, fun i => S^[c i*n] (w.2.2 i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    simp only [first,Function.iterate_mul,Function.iterate_succ_apply']

private lemma iter_second (S : Z → Z) (a : ℕ) (c : Fin r → ℕ) (z : Z) (j : ℕ) :
    (second S a c)^[j] (start z) = (z,orbit S a c z j,fun _ => S^[a*j] z) := by
  unfold orbit
  induction j with
  | zero => simp [start]
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih]
    simp only [second,Function.iterate_mul,Function.iterate_succ_apply']

private def test (G : (Fin (r+1) → Z) → ℝ) (h : Z → ℝ) (g : Fin r → Z → ℝ)
    (w : Space Z r) : ℝ :=
  G w.2.1 * h w.1 * ∏ i, g i (w.2.2 i)

private def before (S : Z → Z) (a : ℕ) (c : Fin r → ℕ) (z : Z)
    (G : (Fin (r+1) → Z) → ℝ) (h : Z → ℝ) (g : Fin r → Z → ℝ)
    (n : ℕ) (y : Fin (r+1) → Z) : ℝ :=
  G y * h (S^[a*n] z) * ∏ i, g i (S^[c i*n] (y 0))

private def after (S : Z → Z) (a : ℕ) (c : Fin r → ℕ)
    (G : (Fin (r+1) → Z) → ℝ) (h : Z → ℝ) (g : Fin r → Z → ℝ)
    (n : ℕ) (y : Fin (r+1) → Z) : ℝ :=
  G y * h (S^[a*n] (y 0)) * ∏ i, g i (S^[c i*n] (y i.succ))

private lemma before_eq (S : Z → Z) (a : ℕ) (c : Fin r → ℕ) (z : Z)
    (G : (Fin (r+1) → Z) → ℝ) (h : Z → ℝ) (g : Fin r → Z → ℝ) (n j : ℕ) :
    test G h g ((first S a c)^[n] ((second S a c)^[j] (start z))) =
      before S a c z G h g n (orbit S a c z j) := by
  rw [iter_second,iter_first]
  simp [test,before,orbit,speeds]

private lemma after_eq (S : Z → Z) (a : ℕ) (c : Fin r → ℕ) (z : Z)
    (G : (Fin (r+1) → Z) → ℝ) (h : Z → ℝ) (g : Fin r → Z → ℝ) (n j : ℕ) :
    test G h g ((first S a c)^[n+j] ((second S a c)^[j] (start z))) =
      after S a c G h g n (orbit S a c z j) := by
  rw [iter_second,iter_first]
  simp only [test,after,orbit,speeds,Fin.cons_zero,Fin.cons_succ,
    ← Function.iterate_add_apply]
  rw [Nat.mul_add a]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [show c i * (n+j) + a*j = c i*n + (a+c i)*j by ring]

private lemma box_limit (l u : ℕ) (φ : ℕ → ℕ → ℝ) (A : ℕ → ℝ)
    (hf : ∀ n, Tendsto (fun J => (∑ j ∈ range J, φ n j) / (J:ℝ)) atTop (𝓝 (A n))) :
    Tendsto (fun J => Shear.box l u J φ) atTop
      (𝓝 ((∑ n ∈ Ioc l u, A n) / ((Ioc l u).card:ℝ))) := by
  have h := (tendsto_finsetSum (Ioc l u) (fun n _ => hf n)).div_const ((u-l:ℕ):ℝ)
  simp only [← Finset.sum_div, div_div, mul_comm _ (((u-l:ℕ):ℝ))] at h
  simpa only [Shear.box, Nat.card_Ioc] using h

variable [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [CompactSpace Z] [SecondCountableTopology Z] [TopologicalSpace.MetrizableSpace Z]

/-- Unique ergodicity of the two commuting translations on the orbit
closure of the distinguished point. -/
def UniqueOnOrbit (S : Z → Z) (a : ℕ) (c : Fin r → ℕ) (z : Z) : Prop :=
  let U := first S a c
  let V := second S a c
  let D := closure (Set.range (fun p : ℕ × ℕ => U^[p.1] (V^[p.2] (start z))))
  ∀ μ ν : ProbabilityMeasure (Space Z r),
    (μ : Measure (Space Z r)) Dᶜ = 0 → (ν : Measure (Space Z r)) Dᶜ = 0 →
    MeasurePreserving U (μ : Measure (Space Z r)) μ →
    MeasurePreserving V (μ : Measure (Space Z r)) μ →
    MeasurePreserving U (ν : Measure (Space Z r)) ν →
    MeasurePreserving V (ν : Measure (Space Z r)) ν → μ = ν

/-- The two continuous averages in Proposition 2.1 differ by a quantity
tending to zero. In the first average every translated gᵢ is evaluated at
the anchor y₀. In the second each gᵢ has its own coordinate. -/
theorem continuous_comparison {S : Z → Z} (hs : Continuous S) (hi : Function.Injective S)
    (a : ℕ) (c : Fin r → ℕ) (z : Z) (hu : UniqueOnOrbit S a c z)
    (ξ : Measure (Fin (r+1) → Z)) [IsProbabilityMeasure ξ]
    (hξ : ∀ F : (Fin (r+1) → Z) → ℝ, Continuous F →
      Tendsto (fun J => (∑ j ∈ range J, F (orbit S a c z j)) / (J:ℝ)) atTop
        (𝓝 (∫ y, F y ∂ξ)))
    (G : (Fin (r+1) → Z) → ℝ) (h : Z → ℝ) (g : Fin r → Z → ℝ)
    (hG : Continuous G) (hh : Continuous h) (hg : ∀ i, Continuous (g i))
    (l u : ℕ → ℕ) (hlen : Tendsto (fun N => u N - l N) atTop atTop) :
    Tendsto (fun N =>
      (∑ n ∈ Ioc (l N) (u N), ∫ y,
        G y * h (S^[a*n] z) * ∏ i, g i (S^[c i*n] (y 0)) ∂ξ) /
          ((Ioc (l N) (u N)).card:ℝ) -
      (∑ n ∈ Ioc (l N) (u N), ∫ y,
        G y * h (S^[a*n] (y 0)) * ∏ i, g i (S^[c i*n] (y i.succ)) ∂ξ) /
          ((Ioc (l N) (u N)).card:ℝ)) atTop (𝓝 0) := by
  have hfirst : Continuous (first S a c) := by unfold first; fun_prop
  have hsecond : Continuous (second S a c) := by unfold second; fun_prop
  have hf : Continuous (test G h g) := by unfold test; fun_prop
  refine Shear.change_variables hfirst hsecond (comm S a c) (first_injective hi a c)
    (start z) hu hf hlen ?_ ?_
  · intro N
    simp only [before_eq]
    refine box_limit _ _ _ _ (fun n => hξ (before S a c z G h g n) ?_)
    unfold before
    fun_prop
  · intro N
    simp only [after_eq]
    refine box_limit _ _ _ _ (fun n => hξ (after S a c G h g n) ?_)
    unfold after
    fun_prop

end
end BLMS.ContinuousComparison

/-!
# Empirical distribution of simultaneous powers

The common starting point is the original symbolic orbit. Its v-th
coordinate visits precisely the times divisible by v. Unique ergodicity
is required only on the indicated orbit closures.
-/
namespace BLMS.Joining
open Filter Finset MeasureTheory Topology
open scoped Classical ENNReal
noncomputable section

section Orbit
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [SecondCountableTopology X] [TopologicalSpace.MetrizableSpace X]

private lemma orbit_limit {T : X → X} (hT : Continuous T) (z : ℕ → X)
    (hz : ∀ n, T (z n) = z (n+1))
    (m : ℕ → ℕ) (hm : ∀ i, 0 < m i) (ht : Tendsto m atTop atTop) :
    ∃ (μ : ProbabilityMeasure X) (φ : ℕ → ℕ),
      (μ : Measure X) (closure (Set.range z))ᶜ = 0 ∧ MeasurePreserving T (μ : Measure X) μ ∧
      ∀ f : X → ℝ, Continuous f →
        Tendsto (fun i => (∑ j ∈ range (m (φ i)), f (z j)) / (m (φ i):ℝ))
          atTop (𝓝 (∫ y, f y ∂(μ : Measure X))) := by
  let w (_ j : ℕ) := z j
  obtain ⟨μ,φ,hφ,hμ⟩ := CompactSpace.tendsto_subseq
    (fun i => Shear.sample w (hm i) (hm i))
  have hct : Tendsto (fun i => Shear.sample w (hm (φ i)) (hm (φ i))) atTop (𝓝 μ) := hμ
  have h₁ := ht.comp hφ.tendsto_atTop
  have h₂ : Tendsto (fun i => m (φ i) - 0) atTop atTop := h₁
  have hi := Shear.both (fun i => hm (φ i)) (fun i => hm (φ i)) h₂ h₁ hct
    continuous_id hT (fun _ _ => rfl) (fun _ j => hz j)
  refine ⟨μ,φ,Shear.supported (fun i => hm (φ i)) (fun i => hm (φ i)) hct
    isClosed_closure (fun _ j => subset_closure (Set.mem_range_self j)),hi.2,?_⟩
  intro f hf
  let F : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.mkOfCompact ⟨f,hf⟩
  have hf' := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hct F
  refine hf'.congr' (Eventually.of_forall fun i => ?_)
  rw [Shear.sample_integral]
  change Shear.box 0 (m (φ i)) (m (φ i)) (fun _ j => f (z j)) = _
  have hpos := hm (φ i)
  simp only [Shear.box,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
  field_simp

/-- On the orbit closure, uniqueness of the invariant probability
makes every Cesàro average converge to its integral. -/
theorem orbit_generic {T : X → X} (hT : Continuous T) (z : ℕ → X)
    (hz : ∀ n, T (z n) = z (n+1)) (μ : ProbabilityMeasure X)
    (hu : ∀ ν : ProbabilityMeasure X, (ν : Measure X) (closure (Set.range z))ᶜ = 0 →
      MeasurePreserving T (ν : Measure X) ν → ν = μ) (f : X → ℝ) (hf : Continuous f) :
    Tendsto (fun M => (∑ j ∈ range M, f (z j)) / (M:ℝ)) atTop
      (𝓝 (∫ y, f y ∂(μ : Measure X))) := by
  rw [Metric.tendsto_atTop]
  by_contra! h
  obtain ⟨ε,hε,he⟩ := h
  choose m hm he' using fun i : ℕ => he (i+1)
  have hp (i) : 0 < m i := (Nat.succ_pos i).trans_le (hm i)
  have ht : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (hm i)) tendsto_id
  obtain ⟨ν,φ,hz',hi,hf'⟩ := orbit_limit hT z hz m hp ht
  obtain rfl := hu ν hz' hi
  obtain ⟨i,hi'⟩ := (Metric.tendsto_nhds.mp (hf' f hf) ε hε).exists
  exact (he' (φ i)).not_gt hi'

end Orbit

open Endpoint
local instance : BorelSpace Space := Pi.borelSpace (X := fun _ : ℕ => Symbolic)

/-- Genericity of the initial diagonal point for the simultaneous powers. -/
def Empirical (A : Set ℕ) (J : ProbabilityMeasure Space) : Prop :=
  ∀ f : Space → ℝ, Continuous f →
    Tendsto (fun M => (∑ j ∈ range M, f (fun v => symbolicShift^[v*j] (symbolicOrbit A 0))) / (M:ℝ))
      atTop (𝓝 (∫ y, f y ∂(J : Measure Space)))

def UniqueTrajectory (A : Set ℕ) : Prop :=
  ∀ J K : ProbabilityMeasure Space,
    (J : Measure Space) (closure (Set.range
      (fun j : ℕ => fun v : ℕ => symbolicShift^[v*j] (symbolicOrbit A 0))))ᶜ = 0 →
    (K : Measure Space) (closure (Set.range
      (fun j : ℕ => fun v : ℕ => symbolicShift^[v*j] (symbolicOrbit A 0))))ᶜ = 0 →
    MeasurePreserving shift (J : Measure Space) J →
    MeasurePreserving shift (K : Measure Space) K → J = K

def UniqueSymbolic (A : Set ℕ) (μ : ProbabilityMeasure Symbolic) : Prop :=
  ∀ ν : ProbabilityMeasure Symbolic, (ν : Measure Symbolic) (closure (Set.range (symbolicOrbit A)))ᶜ = 0 →
    MeasurePreserving symbolicShift (ν : Measure Symbolic) ν → ν = μ

private lemma multiples (A : Set ℕ) {v : ℕ} (hv : 0 < v) (M : ℕ) (f : Symbolic → ℝ) :
    (∑ j ∈ range M, f (symbolicShift^[v*j] (symbolicOrbit A 0))) =
      ∑ k ∈ range (v*M), (clock v).indicator f (symbolicOrbit A k) := by
  have he : (∑ k ∈ range (v*M) with v ∣ k, f (symbolicOrbit A k)) =
      ∑ k ∈ range (v*M), (clock v).indicator f (symbolicOrbit A k) := by
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by simp [Set.indicator,orbit_clock A hv]
  rw [← he]
  refine sum_bij (fun j _ => v*j) ?_ ?_ ?_ ?_
  · intro j hj
    refine mem_filter.mpr ⟨mem_range.mpr ?_,dvd_mul_right _ _⟩
    exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) hv
  · exact fun _ _ _ _ h => Nat.mul_left_cancel hv h
  · intro k hk
    obtain ⟨h,n,rfl⟩ := mem_filter.mp hk
    exact ⟨n,mem_range.mpr ((Nat.mul_lt_mul_left hv).mp (mem_range.mp h)),rfl⟩
  · intro j _
    simp [orbit_iterate]

/-- Averaging the v-th coordinate through time M is the same as
averaging on the zero clock cell through time vM. -/
theorem empirical_marginals {A : Set ℕ} {μ : ProbabilityMeasure Symbolic}
    {J : ProbabilityMeasure Space} (he : Empirical A J) (hm : UniqueSymbolic A μ) :
    Marginals J μ := by
  intro v hv
  have hcont := (continuous_apply v : Continuous (fun y : Space => y v))
  let _ : IsFiniteMeasure ((v:ℝ≥0∞) • (μ : Measure Symbolic).restrict (clock v)) :=
    ⟨by rw [smul_apply,smul_eq_mul]; finiteness⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hcont.measurable.aemeasurable f.continuous.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul,
    ← integral_indicator (clock_clopen v).isClosed.measurableSet]
  have h₁ := he (fun y => f (y v)) (f.continuous.comp hcont)
  have h₂ := orbit_generic symbolicShift.continuous (symbolicOrbit A) (symbolic_next A)
    μ hm ((clock v).indicator f) ((clock_clopen v).continuous_indicator f.continuous)
  have ht : Tendsto (fun i : ℕ => v*i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left i hv) tendsto_id
  refine tendsto_nhds_unique h₁ (((h₂.comp ht).const_mul (v:ℝ)).congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with i hi
  change (v : ℝ) * ((_ : ℝ) / ((v*i:ℕ) : ℝ)) =
    (∑ j ∈ range i, f (symbolicShift^[v*j] (symbolicOrbit A 0))) / (i : ℝ)
  rw [multiples A hv i f,Nat.cast_mul]
  field_simp

/-- A unique invariant probability on the trajectory closure yields
the required joining. The other uniqueness assumption identifies the
marginal at speed one. -/
theorem empirical_exists (A : Set ℕ) (μ : ProbabilityMeasure Symbolic)
    (hu : UniqueTrajectory A) (hm : UniqueSymbolic A μ) :
    ∃ J : ProbabilityMeasure Space, Marginals J μ ∧ MeasurePreserving shift (J : Measure Space) J ∧
      Empirical A J := by
  let z (n : ℕ) := trajectory n (symbolicOrbit A 0)
  have hz (n : ℕ) : shift (z n) = z (n+1) := trajectory_next _ _
  obtain ⟨J,_,hs,hi,_⟩ := orbit_limit continuous_shift z hz (fun n => n+1) (fun n => Nat.succ_pos n)
    (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id)
  have he : Empirical A J :=
    orbit_generic continuous_shift z hz J (fun K hk hk' => hu K J hk hs hk' hi)
  exact ⟨J,empirical_marginals he hm,hi,he⟩

private lemma factor_value {A : Set ℕ} (hu : UniqueTrajectory A)
    {J : ProbabilityMeasure Space}
    (hs : (J : Measure Space) (closure (Set.range
      (fun n => trajectory n (symbolicOrbit A 0))))ᶜ = 0)
    (hi : MeasurePreserving shift (J : Measure Space) J)
    (f : BoundedContinuousFunction Symbolic ℝ)
    {z : Symbolic} (hz : z ∈ closure (Set.range (symbolicOrbit A))) :
    Tendsto (fun M => (∑ j ∈ range M, f (symbolicShift^[j] z)) / (M:ℝ))
      atTop (𝓝 (∫ y, f (y 1) ∂(J : Measure Space))) := by
  let W (n : ℕ) := trajectory n (symbolicOrbit A 0)
  let D := closure (Set.range W)
  let π (y : Space) := y 1
  have hc : Continuous π := continuous_apply 1
  have hd : IsClosed D := isClosed_closure
  have hsub : closure (Set.range (symbolicOrbit A)) ⊆ π '' D := by
    refine closure_minimal ?_ (hd.isCompact.image hc).isClosed
    rintro _ ⟨n,rfl⟩
    refine ⟨W n,subset_closure ⟨n,rfl⟩,?_⟩
    simp [π,W,trajectory,orbit_iterate]
  obtain ⟨y,hy,rfl⟩ := hsub hz
  have hmap : Set.MapsTo shift (Set.range W) (Set.range W) := by
    rintro _ ⟨n,rfl⟩
    exact ⟨n+1,(trajectory_next _ _).symm⟩
  have hd' : closure (Set.range (fun n => shift^[n] y)) ⊆ D := by
    refine closure_minimal ?_ hd
    rintro _ ⟨n,rfl⟩
    induction n with
    | zero => exact hy
    | succ n ih =>
      change shift^[n+1] y ∈ D
      rw [Function.iterate_succ_apply']
      exact hmap.closure continuous_shift ih
  have e (j : ℕ) : π (shift^[j] y) = symbolicShift^[j] (π y) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' symbolicShift,← ih]
      rfl
  have ht := orbit_generic continuous_shift (fun n => shift^[n] y)
    (fun n => (Function.iterate_succ_apply' _ _ _).symm) J
    (fun K hK hk => hu K J (measure_mono_null (Set.compl_subset_compl.mpr hd') hK)
      hs hk hi) (fun w => f (π w)) (f.continuous.comp hc)
  simp only [e] at ht
  exact ht

private lemma integral_value {A : Set ℕ} (hu : UniqueTrajectory A)
    {J : ProbabilityMeasure Space}
    (hs : (J : Measure Space) (closure (Set.range
      (fun n => trajectory n (symbolicOrbit A 0))))ᶜ = 0)
    (hi : MeasurePreserving shift (J : Measure Space) J)
    {μ : ProbabilityMeasure Symbolic}
    (hp : MeasurePreserving symbolicShift (μ : Measure Symbolic) μ)
    (hm : (μ : Measure Symbolic) (closure (Set.range (symbolicOrbit A)))ᶜ = 0)
    (f : BoundedContinuousFunction Symbolic ℝ) :
    (∫ z, f z ∂(μ : Measure Symbolic)) = ∫ y, f (y 1) ∂(J : Measure Space) := by
  let g (j : ℕ) (z : Symbolic) := f (symbolicShift^[j] z)
  let V (n : ℕ) (z : Symbolic) := (∑ j ∈ range n, g j z) / (n:ℝ)
  let c := ∫ y, f (y 1) ∂(J : Measure Space)
  have hc (j : ℕ) : Continuous (g j) := f.continuous.comp (symbolicShift.continuous.iterate j)
  have hv (n : ℕ) : Continuous (V n) :=
    (continuous_finsetSum _ (fun j _ => hc j)).div_const _
  have hb (n : ℕ) : ∀ᵐ z ∂(μ : Measure Symbolic), ‖V n z‖ ≤ ‖f‖ := by
    filter_upwards with z
    by_cases hn : n = 0
    · simp [V,hn]
    have hpos : (0:ℝ) < n := by positivity
    unfold V
    rw [norm_div,Real.norm_of_nonneg hpos.le,div_le_iff₀ hpos,mul_comm]
    refine (norm_sum_le _ _).trans ?_
    simpa only [card_range,nsmul_eq_mul] using
      sum_le_card_nsmul (range n) (fun j => ‖g j z‖) ‖f‖
        (fun j _ => f.norm_coe_le_norm (symbolicShift^[j] z))
  have ht := tendsto_integral_of_dominated_convergence (μ := (μ : Measure Symbolic))
    (F := V) (f := fun _ => c) (fun _ => ‖f‖) (fun n => (hv n).aestronglyMeasurable)
    (integrable_const _) hb (by
      have hm' : ∀ᵐ z ∂(μ : Measure Symbolic), z ∈ closure (Set.range (symbolicOrbit A)) := ae_iff.mpr hm
      exact hm'.mono fun _ hz => factor_value hu hs hi f hz)
  rw [integral_const,probReal_univ,one_smul] at ht
  have hV : Tendsto (fun n => ∫ z, V n z ∂(μ : Measure Symbolic)) atTop
      (𝓝 (∫ z, f z ∂(μ : Measure Symbolic))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have he (j : ℕ) : (∫ z, g j z ∂(μ : Measure Symbolic)) = ∫ z, f z ∂(μ : Measure Symbolic) := by
      unfold g
      rw [← integral_map (hp.iterate j).measurable.aemeasurable
        f.continuous.aestronglyMeasurable,(hp.iterate j).map_eq]
    unfold V
    rw [integral_div, integral_finsetSum _ (fun j _ =>
      (hc j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp only [he,sum_const,card_range,nsmul_eq_mul]
    field_simp
  exact tendsto_nhds_unique hV ht

/-- Unique ergodicity passes to the first coordinate of the trajectory.
Every point of the symbolic orbit closure has a lift, and the pointwise
limit on the trajectory is independent of that lift. -/
theorem unique_symbolic (A : Set ℕ) (μ : ProbabilityMeasure Symbolic)
    (hu : UniqueTrajectory A) (hp : MeasurePreserving symbolicShift (μ : Measure Symbolic) μ)
    (hs : ∀ᵐ z ∂(μ : Measure Symbolic), ∀ k : ℕ,
      z ∈ closure (Set.range fun n => symbolicOrbit A (n+k))) :
    UniqueSymbolic A μ := by
  let z (n : ℕ) := trajectory n (symbolicOrbit A 0)
  have hz (n : ℕ) : shift (z n) = z (n+1) := trajectory_next _ _
  obtain ⟨J,_,hJ,hi,_⟩ := orbit_limit continuous_shift z hz (fun n => n+1) (fun n => Nat.succ_pos n)
    (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id)
  have hm : (μ : Measure Symbolic) (closure (Set.range (symbolicOrbit A)))ᶜ = 0 := by
    exact ae_iff.mp (show ∀ᵐ y ∂(μ : Measure Symbolic), y ∈ closure (Set.range (symbolicOrbit A))
      from hs.mono fun _ hy => hy 0)
  intro ν hn ht
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  exact (integral_value hu hJ hi ht hn f).trans (integral_value hu hJ hi hp hm f).symm

/-- The only uniqueness needed is on the simultaneous trajectory. -/
theorem empirical_of_unique (A : Set ℕ) (μ : ProbabilityMeasure Symbolic)
    (hu : UniqueTrajectory A) (hp : MeasurePreserving symbolicShift (μ : Measure Symbolic) μ)
    (hs : ∀ᵐ z ∂(μ : Measure Symbolic), ∀ k : ℕ,
      z ∈ closure (Set.range fun n => symbolicOrbit A (n+k))) :
    ∃ J : ProbabilityMeasure Space, Marginals J μ ∧ MeasurePreserving shift (J : Measure Space) J ∧
      Empirical A J :=
  empirical_exists A μ hu (unique_symbolic A μ hu hp hs)

end
end BLMS.Joining

/-!
# Change of variables for clopen cylinders of the symbolic system
-/

namespace BLMS.Joining
open Filter Finset MeasureTheory Topology Endpoint Realisation
open scoped Classical
noncomputable section

local instance (k : ℕ) : BorelSpace (Fin k → Symbolic) :=
  Pi.borelSpace (X := fun _ : Fin k => Symbolic)

namespace CylinderComparison

abbrev speed (S : Finset ℕ) (i : Fin S.card) := (S.equivFin.symm i).val

def project (a : ℕ) (S : Finset ℕ) (y : Space) : Fin (S.card+1) → Symbolic :=
  fun i => y ((Fin.cons a (speed S) : Fin (S.card+1) → ℕ) i)

lemma project_cts (a : ℕ) (S : Finset ℕ) : Continuous (project a S) :=
  by unfold project; fun_prop

def val (F : Set Symbolic) : Symbolic → ℝ := F.indicator (fun _ => 1)

def score (S : Finset ℕ) (U : ℕ → Set Symbolic) (F : Set Symbolic)
    (y : Fin (S.card+1) → Symbolic) : ℝ :=
  val F (y 0) * ∏ i, val (U (speed S i)) (y i.succ)

def event (a : ℕ) (S : Finset ℕ) (U : ℕ → Set Symbolic) (F : Set Symbolic) :
    Set Space := {y | y a ∈ F ∧ ∀ v ∈ S, y v ∈ U v}

lemma event_meas (a : ℕ) (S : Finset ℕ) {U : ℕ → Set Symbolic} (hU : ∀ v, IsClopen (U v))
    {F : Set Symbolic} (hF : IsClopen F) :
    MeasurableSet (event a S U F) := by
  unfold event
  rw [Set.ofPred_and,Set.ofPred_forall]
  refine (hF.isClosed.measurableSet.preimage (measurable_pi_apply a)).inter
    (MeasurableSet.iInter fun v => ?_)
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => (hU v).isClosed.measurableSet.preimage (measurable_pi_apply v)

lemma score_eq (a : ℕ) (S : Finset ℕ) (U : ℕ → Set Symbolic) (F : Set Symbolic)
    (y : Space) : score S U F (project a S y) = if y ∈ event a S U F then 1 else 0 := by
  have hall : (∀ i, y (speed S i) ∈ U (speed S i)) ↔ ∀ v ∈ S, y v ∈ U v := by
    refine ⟨fun h v hv => ?_,fun h i => h _ (S.equivFin.symm i).property⟩
    simpa only [speed,Equiv.symm_apply_apply] using h (S.equivFin ⟨v,hv⟩)
  simp only [score,project,Fin.cons_zero,Fin.cons_succ,val,Set.indicator_apply,
    Finset.prod_ite_zero,mem_univ,true_implies,Finset.prod_const_one,hall,event,Set.mem_ofPred_eq]
  by_cases hy : y a ∈ F <;> simp [hy]

lemma integral_event (J : ProbabilityMeasure Space) (a : ℕ) (S : Finset ℕ)
    {U : ℕ → Set Symbolic} (hU : ∀ v, IsClopen (U v)) {F : Set Symbolic} (hF : IsClopen F)
    {T : Space → Space} (hT : Measurable T) :
    (∫ y, score S U F (project a S y) * score S U F (project a S (T y)) ∂(J : Measure Space)) =
    (J : Measure Space).real (event a S U F ∩ T ⁻¹' event a S U F) := by
  have hm := event_meas a S hU hF
  rw [← integral_indicator_one (hm.inter (hm.preimage hT))]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [score_eq, Set.indicator_apply, Pi.one_apply, Set.mem_inter_iff,Set.mem_preimage]
  by_cases hy : y ∈ event a S U F <;> simp [hy]

def from_anchor (A : Set ℕ) (a n : ℕ) (y : Space) (v : ℕ) : Symbolic :=
  if v = a then symbolicShift^[a*n] (symbolicOrbit A 0) else symbolicShift^[(v-a)*n] (y a)

def from_each (a n : ℕ) (y : Space) (v : ℕ) : Symbolic :=
  symbolicShift^[(if v = a then a else v-a)*n] (y v)

lemma obs_eq (A : Set ℕ) (J : ProbabilityMeasure Space) (a : ℕ) (S : Finset ℕ)
    (hS : ∀ v ∈ S, a < v) {U : ℕ → Set Symbolic} (hU : ∀ v, IsClopen (U v))
    {F : Set Symbolic} (hF : IsClopen F) (n : ℕ) :
    (∫ y, score S U F (project a S y) *
      score S U F (project a S (from_anchor A a n y)) ∂(J : Measure Space)) =
    if symbolicShift^[a*n] (symbolicOrbit A 0) ∈ F then
      (anchor J a S U).real (F ∩ shifted a S U n) else 0 := by
  have hm : Measurable (from_anchor A a n) := by
    refine Measurable.of_eval fun v => ?_
    unfold from_anchor
    split_ifs
    · exact measurable_const
    exact (symbolicShift.measurable.iterate _).comp (measurable_pi_apply a)
  rw [integral_event J a S hU hF hm]
  split_ifs with h
  · have hme : MeasurableSet (F ∩ shifted a S U n) := by
      apply hF.isClosed.measurableSet.inter
      unfold shifted
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
        (hU v).isClosed.measurableSet.preimage (symbolicShift.measurable.iterate _)
    have hev : Measurable (fun y : Space => y a) := measurable_pi_apply a
    rw [measureReal_def,measureReal_def,anchor,Measure.map_apply hev hme,
      Measure.restrict_apply (hme.preimage hev)]
    congr 2
    ext y
    constructor
    · rintro ⟨⟨hy,hys⟩,_,ht⟩
      refine ⟨⟨hy,fun v hv => ?_⟩,hys⟩
      simpa only [from_anchor,ite_eq_right (ne_of_gt (hS v hv))] using ht v hv
    · rintro ⟨⟨hy,ht⟩,hys⟩
      refine ⟨⟨hy,hys⟩,by simpa [from_anchor] using h,fun v hv => ?_⟩
      simpa only [from_anchor,ite_eq_right (ne_of_gt (hS v hv))] using ht v hv
  · have he : from_anchor A a n ⁻¹' event a S U F = ∅ := by
      ext y
      exact iff_of_false (fun hw => h (by simpa [from_anchor] using hw.1)) id
    simp [he]

lemma corr_eq (J : ProbabilityMeasure Space) (a : ℕ) (S : Finset ℕ)
    (hS : ∀ v ∈ S, a < v) {U : ℕ → Set Symbolic} (hU : ∀ v, IsClopen (U v))
    {F : Set Symbolic} (hF : IsClopen F) (n : ℕ) :
    let W := fun v => if v = a then F else U v
    let u := fun v => if v = a then a else v-a
    (∫ y, score S U F (project a S y) *
      score S U F (project a S (from_each a n y)) ∂(J : Measure Space)) =
    (J : Measure Space).real
      (cylinder (insert a S) W ∩ cylinder (insert a S) (returned u W n)) := by
  intro W u
  have hm : Measurable (from_each a n) := Measurable.of_eval fun v =>
    (symbolicShift.measurable.iterate _).comp (measurable_pi_apply v)
  have he : event a S U F = cylinder (insert a S) W := by
    ext y
    constructor
    · rintro ⟨hy,hys⟩ v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · simpa [W] using hy
      simpa [W,ne_of_gt (hS v hv)] using hys v hv
    · intro hy
      exact ⟨by simpa [W] using hy a (mem_insert_self _ _),fun v hv =>
        by simpa [W,ne_of_gt (hS v hv)] using hy v (mem_insert_of_mem hv)⟩
  rw [integral_event J a S hU hF hm,he]
  rfl

lemma empirical_project (A : Set ℕ) (J : ProbabilityMeasure Space)
    (a : ℕ) (S : Finset ℕ) (hS : ∀ v ∈ S, a < v) (he : Empirical A J)
    (f : (Fin (S.card+1) → Symbolic) → ℝ) (hf : Continuous f) :
    Tendsto (fun M => (∑ j ∈ range M, f (ContinuousComparison.orbit symbolicShift a
      (fun i => speed S i - a) (symbolicOrbit A 0) j)) / (M:ℝ)) atTop
      (𝓝 (∫ w, f w ∂((J : Measure Space).map (project a S)))) := by
  have hπ := project_cts a S
  rw [integral_map hπ.measurable.aemeasurable hf.aestronglyMeasurable]
  have heq (j : ℕ) : project a S (fun v => symbolicShift^[v*j] (symbolicOrbit A 0)) =
      ContinuousComparison.orbit symbolicShift a (fun i => speed S i - a) (symbolicOrbit A 0) j := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [project,ContinuousComparison.orbit,ContinuousComparison.speeds]
    · have h : a ≤ speed S k := (hS _ (S.equivFin.symm k).property).le
      simp [project,ContinuousComparison.orbit,ContinuousComparison.speeds,Nat.add_sub_of_le h]
  simpa only [Function.comp_apply,heq] using he _ (hf.comp hπ)

end CylinderComparison
open CylinderComparison

/-- For empirical laws with unique ergodicity of the indicated pair of
translations, the two symbolic averages agree in the limit. -/
theorem observed_sub_corr (A : Set ℕ) (J : ProbabilityMeasure Space) (a : ℕ) (S : Finset ℕ)
    (hS : ∀ v ∈ S, a < v) (U : ℕ → Set Symbolic) (hU : ∀ v, IsClopen (U v))
    (F : Set Symbolic) (hF : IsClopen F) (l r : ℕ → ℕ)
    (hlen : Tendsto (fun N => r N - l N) atTop atTop)
    (hu : ContinuousComparison.UniqueOnOrbit symbolicShift a
      (fun i : Fin S.card => (S.equivFin.symm i).val - a) (symbolicOrbit A 0))
    (he : Empirical A J) :
    Tendsto (fun N => observed A J a S U F l r N - corr J a S U F l r N) atTop (𝓝 0) := by
  let c := fun i : Fin S.card => speed S i - a
  let π := project a S
  let ξ := (J : Measure Space).map π
  have hπ : Continuous π := project_cts a S
  have : IsProbabilityMeasure ξ := by
    unfold ξ
    rw [← ProbabilityMeasure.toMeasure_map]
    infer_instance
  let G := score S U F
  let h := val F
  let g := fun i => val (U (speed S i))
  have hh : Continuous h := hF.continuous_indicator continuous_const
  have hg : ∀ i, Continuous (g i) := fun i => (hU _).continuous_indicator continuous_const
  have hG : Continuous G := by
    change Continuous (fun y : Fin (S.card+1) → Symbolic => h (y 0) * ∏ i, g i (y i.succ))
    fun_prop
  have ht := ContinuousComparison.continuous_comparison symbolicShift.continuous
    symbolicShift.injective a c (symbolicOrbit A 0) hu ξ (empirical_project A J a S hS he)
    G h g hG hh hg l r hlen
  have hv (i : Fin S.card) : speed S i ≠ a := ne_of_gt (hS _ (S.equivFin.symm i).property)
  have hp (f : (Fin (S.card+1) → Symbolic) → ℝ) (hf : Continuous f) :
      (∫ y, f y ∂ξ) = ∫ y, f (π y) ∂(J : Measure Space) :=
    integral_map hπ.measurable.aemeasurable hf.aestronglyMeasurable
  refine ht.congr' (.of_forall fun N => ?_)
  unfold observed mean corr
  dsimp only
  congr 2
  · refine sum_congr rfl fun n _ => ?_
    rw [hp _ (by fun_prop),← obs_eq A J a S hS hU hF n]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [mul_assoc,π,G,score,project,h,g,Fin.cons_zero,Fin.cons_succ,from_anchor,
      ite_true,ite_eq_right (hv _),c]
  · refine sum_congr rfl fun n _ => ?_
    rw [hp _ (by fun_prop),← corr_eq J a S hS hU hF n]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [mul_assoc,π,G,score,project,h,g,Fin.cons_zero,Fin.cons_succ,from_each,
      ite_true,ite_eq_right (hv _),c]

end
end BLMS.Joining

/-!
# Projecting a two-parameter orbit to all positive powers

The middle coordinates are fixed by the first transformation. Uniqueness
on each two-parameter orbit therefore identifies averages on each finite
list of positive speeds. The speed-zero coordinate is fixed on the whole
trajectory, so finite truncations determine its full law.
-/
namespace BLMS.Joining
open Filter MeasureTheory Topology Finset Endpoint
open scoped Classical
noncomputable section

namespace PairProjection

section General
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [SecondCountableTopology X] [TopologicalSpace.MetrizableSpace X]

def plane (U V : X → X) (x : X) :=
  closure (Set.range (fun p : ℕ × ℕ => U^[p.1] (V^[p.2] x)))

private lemma line_limit {U V : X → X} (hu : Continuous U) (hv : Continuous V)
    (hc : Function.Commute U V) {x y : X} (hy : y ∈ plane U V x)
    (m : ℕ → ℕ) (hm : ∀ i, 0 < m i) (ht : Tendsto m atTop atTop) :
    ∃ (μ : ProbabilityMeasure X) (φ : ℕ → ℕ), (μ : Measure X) (plane U V x)ᶜ = 0 ∧
      MeasurePreserving U (μ : Measure X) μ ∧ MeasurePreserving V (μ : Measure X) μ ∧
      ∀ f : X → ℝ, Continuous f → (∀ w, f (U w) = f w) →
        Tendsto (fun i => (∑ j ∈ range (m (φ i)), f (V^[j] y)) / (m (φ i):ℝ))
          atTop (𝓝 (∫ z, f z ∂(μ : Measure X))) := by
  let z (n j : ℕ) := U^[n] (V^[j] y)
  obtain ⟨μ,φ,hφ,hμ⟩ := CompactSpace.tendsto_subseq
    (fun i => Shear.sample z (hm i) (hm i))
  have hct : Tendsto (fun i => Shear.sample z (hm (φ i)) (hm (φ i))) atTop (𝓝 μ) := hμ
  have h₁ := ht.comp hφ.tendsto_atTop
  have h₂ : Tendsto (fun i => m (φ i) - 0) atTop atTop := h₁
  have hi := Shear.both (fun i => hm (φ i)) (fun i => hm (φ i)) h₂ h₁ hct hu hv
    (fun n j => (Function.iterate_succ_apply' U n _).symm)
    (fun n j => by unfold z; rw [Function.iterate_succ_apply' V j]; exact (hc.iterate_left n).symm _)
  have hmem (n j : ℕ) : z n j ∈ plane U V x := by
    let R := Set.range (fun p : ℕ × ℕ => U^[p.1] (V^[p.2] x))
    have hmap : Set.MapsTo (U^[n] ∘ V^[j]) R R := by
      rintro _ ⟨⟨k,l⟩,rfl⟩
      refine ⟨(n+k,j+l),?_⟩
      simp only [Function.comp_apply, Function.iterate_add_apply,
        (hc.iterate_iterate k j).symm (V^[l] x)]
    exact hmap.closure ((hu.iterate n).comp (hv.iterate j)) hy
  refine ⟨μ,φ,Shear.supported (fun i => hm (φ i)) (fun i => hm (φ i)) hct
    isClosed_closure hmem,hi.1,hi.2,?_⟩
  intro f hf hfix
  let F : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.mkOfCompact ⟨f,hf⟩
  have hf' := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hct F
  refine hf'.congr' (Eventually.of_forall fun i => ?_)
  rw [Shear.sample_integral]
  change Shear.box 0 (m (φ i)) (m (φ i)) (fun n j => f (z n j)) = _
  have hpos := hm (φ i)
  have eq (n j : ℕ) : f (z n j) = f (V^[j] y) := by
    unfold z
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',hfix,ih]
  simp only [eq,Shear.box,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
  field_simp

private lemma common {U V : X → X} (hu : Continuous U) (hv : Continuous V)
    (hc : Function.Commute U V) (x : X)
    (huni : ∀ μ ν : ProbabilityMeasure X, (μ : Measure X) (plane U V x)ᶜ = 0 →
      (ν : Measure X) (plane U V x)ᶜ = 0 → MeasurePreserving U (μ : Measure X) μ →
      MeasurePreserving V (μ : Measure X) μ → MeasurePreserving U (ν : Measure X) ν →
      MeasurePreserving V (ν : Measure X) ν → μ = ν)
    (f : X → ℝ) (hf : Continuous f) (hfix : ∀ w, f (U w) = f w) :
    ∃ c : ℝ, ∀ y ∈ plane U V x,
      Tendsto (fun n => (∑ j ∈ range n, f (V^[j] y)) / (n:ℝ)) atTop (𝓝 c) := by
  have hx : x ∈ plane U V x := subset_closure ⟨(0,0),rfl⟩
  obtain ⟨μ,_,hs,hi,hj,_⟩ := line_limit hu hv hc hx (fun n => n+1) (fun n => Nat.succ_pos n)
    (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id)
  refine ⟨∫ z, f z ∂(μ : Measure X),?_⟩
  intro y hy
  rw [Metric.tendsto_atTop]
  by_contra! h
  obtain ⟨ε,hε,he⟩ := h
  choose m hm he' using fun i : ℕ => he (i+1)
  have hp (i) : 0 < m i := (Nat.succ_pos i).trans_le (hm i)
  have ht : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (hm i)) tendsto_id
  obtain ⟨ν,φ,hs',hi',hj',hf'⟩ := line_limit hu hv hc hy m hp ht
  obtain rfl := huni ν μ hs' hs hi' hj' hi hj
  obtain ⟨i,hg⟩ := (Metric.tendsto_nhds.mp (hf' f hf hfix) ε hε).exists
  exact (he' (φ i)).not_gt hg
end General

open ContinuousComparison
local instance : BorelSpace Joining.Space := Pi.borelSpace (X := fun _ : ℕ => Symbolic)

local instance (k : ℕ) : BorelSpace (Fin k → Symbolic) :=
  Pi.borelSpace (X := fun _ : Fin k => Symbolic)
local instance (k : ℕ) : BorelSpace (ContinuousComparison.Space Symbolic k) :=
  Prod.borelSpace (α:=Symbolic) (β:=(Fin (k+1) → Symbolic) × (Fin k → Symbolic))
variable (S : Finset ℕ)

private def gaps (i : Fin S.card) := (S.equivFin.symm i).val - 1

private abbrev up := first symbolicShift 1 (gaps S)
private abbrev across := second symbolicShift 1 (gaps S)

private def lift (x : Symbolic) (y : Joining.Space) : ContinuousComparison.Space Symbolic S.card :=
  (x,fun i => y (speeds 1 (gaps S) i),fun _ => y 1)

private def trim (x : Symbolic) (w : ContinuousComparison.Space Symbolic S.card) : Joining.Space :=
  fun v => if v = 1 then w.2.1 0
    else if h : v ∈ S then w.2.1 (S.equivFin ⟨v,h⟩).succ else x

private lemma cts_trim (x : Symbolic) : Continuous (trim S x) := by
  refine continuous_pi fun v => ?_
  by_cases h : v = 1
  · simp only [trim,h,ite_true]
    fun_prop
  · by_cases hv : v ∈ S
    · simp only [trim,ite_eq_right h,dite_eq_left hv]
      fun_prop
    · simp only [trim,ite_eq_right h,dite_eq_right hv]
      exact continuous_const

private lemma lift_shift (x : Symbolic) (y : Joining.Space) :
    lift S x (shift y) = across S (lift S x y) := rfl

private lemma lift_mem (x : Symbolic) (y : Joining.Space)
    (hy : y ∈ closure (Set.range (fun n => trajectory n x))) :
    lift S x y ∈ plane (up S) (across S) (ContinuousComparison.start x) := by
  have hmap : Set.MapsTo (lift S x) (Set.range (fun n => trajectory n x))
      (Set.range (fun p : ℕ × ℕ => (up S)^[p.1] ((across S)^[p.2] (ContinuousComparison.start x)))) := by
    rintro _ ⟨n,rfl⟩
    refine ⟨(0,n),?_⟩
    change (across S)^[n] (ContinuousComparison.start x) = lift S x (trajectory n x)
    induction n with
    | zero =>
      unfold lift
      simp [trajectory,ContinuousComparison.start]
    | succ n ih => rw [Function.iterate_succ_apply',ih,← lift_shift,trajectory_next]
  have hcont : Continuous (lift S x) := by unfold lift; fun_prop
  exact hmap.closure hcont hy

private lemma trim_lift (hS : ∀ v ∈ S, 1 < v)
    (x : Symbolic) (y : Joining.Space) (v : ℕ) (hv : v ∈ S) :
    trim S x (lift S x y) v = y v := by
  have h := hS v hv
  simp [trim,lift,speeds,gaps,h.ne',hv,Nat.add_sub_of_le h.le]

private lemma finite_mean (x : Symbolic)
    (hu : UniqueOnOrbit symbolicShift 1 (gaps S) x)
    (f : BoundedContinuousFunction Joining.Space ℝ) :
    ∃ c : ℝ, ∀ y ∈ closure (Set.range (fun n => trajectory n x)),
      Tendsto (fun M => (∑ j ∈ range M,
        f (trim S x (lift S x (shift^[j] y)))) / (M:ℝ)) atTop (𝓝 c) := by
  have h₁ : Continuous (up S) := by unfold up first; fun_prop
  have h₂ : Continuous (across S) := by unfold across second; fun_prop
  have hc : Function.Commute (up S) (across S) :=
    fun w => Prod.ext rfl (Prod.ext rfl
      (funext fun i => (Function.Commute.refl symbolicShift).iterate_iterate (gaps S i) 1 (w.2.2 i)))
  obtain ⟨c,h⟩ := common h₁ h₂ hc (ContinuousComparison.start x) hu (fun w => f (trim S x w))
    (f.continuous.comp (cts_trim S x)) (fun _ => rfl)
  refine ⟨c,?_⟩
  intro y hy
  have e (j : ℕ) : lift S x (shift^[j] y) = (across S)^[j] (lift S x y) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',lift_shift,ih,Function.iterate_succ_apply']
  simp only [e]
  exact h _ (lift_mem S x y hy)

private lemma finite_integral (x : Symbolic) (f : BoundedContinuousFunction Joining.Space ℝ)
    (J : ProbabilityMeasure Joining.Space)
    (hs : (J : Measure Joining.Space) (closure (Set.range (fun n => trajectory n x)))ᶜ = 0)
    (hi : MeasurePreserving shift (J : Measure Joining.Space) J)
    {c : ℝ}
    (ht : ∀ y ∈ closure (Set.range (fun n => trajectory n x)),
      Tendsto (fun M => (∑ j ∈ range M,
        f (trim S x (lift S x (shift^[j] y)))) / (M:ℝ)) atTop (𝓝 c)) :
    (∫ y, f (trim S x (lift S x y)) ∂(J : Measure Joining.Space)) = c := by
  let F (y : Joining.Space) := f (trim S x (lift S x y))
  have hF : Continuous F := f.continuous.comp ((cts_trim S x).comp (by unfold lift; fun_prop))
  let V (n : ℕ) (y : Joining.Space) := (∑ j ∈ range n, F (shift^[j] y)) / (n:ℝ)
  have hc (j : ℕ) : Continuous (fun y => F (shift^[j] y)) := hF.comp (continuous_shift.iterate j)
  have hv (n : ℕ) : Continuous (V n) :=
    (continuous_finsetSum _ (fun j _ => hc j)).div_const _
  have hb (n : ℕ) : ∀ᵐ y ∂(J : Measure Joining.Space), ‖V n y‖ ≤ ‖f‖ := by
    filter_upwards with y
    by_cases hn : n = 0
    · simp [V,hn]
    have hpos : (0:ℝ) < n := by positivity
    unfold V
    rw [norm_div,Real.norm_of_nonneg hpos.le,div_le_iff₀ hpos,mul_comm]
    refine (norm_sum_le _ _).trans ?_
    simpa only [card_range,nsmul_eq_mul] using
      sum_le_card_nsmul (range n) (fun j => ‖F (shift^[j] y)‖) ‖f‖
        (fun j _ => f.norm_coe_le_norm (trim S x (lift S x (shift^[j] y))))
  have hm : ∀ᵐ y ∂(J : Measure Joining.Space), y ∈ closure (Set.range (fun n => trajectory n x)) :=
    ae_iff.mpr hs
  have hlim := tendsto_integral_of_dominated_convergence (μ := (J : Measure Joining.Space))
    (F := V) (f := fun _ => c) (fun _ => ‖f‖) (fun n => (hv n).aestronglyMeasurable)
    (integrable_const _) hb (hm.mono ht)
  rw [integral_const,probReal_univ,one_smul] at hlim
  have hV : Tendsto (fun n => ∫ y, V n y ∂(J : Measure Joining.Space)) atTop
      (𝓝 (∫ y, F y ∂(J : Measure Joining.Space))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have he (j : ℕ) : (∫ y, F (shift^[j] y) ∂(J : Measure Joining.Space)) =
        ∫ y, F y ∂(J : Measure Joining.Space) := by
      rw [← integral_map (hi.iterate j).measurable.aemeasurable
        hF.aestronglyMeasurable,(hi.iterate j).map_eq]
    unfold V
    rw [integral_div, integral_finsetSum _ (fun j _ =>
      (hc j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp only [he,sum_const,card_range,nsmul_eq_mul]
    field_simp
  exact tendsto_nhds_unique hV hlim

private def levels (n : ℕ) := Ioc 1 n

private lemma restore (x : Symbolic) (f : BoundedContinuousFunction Joining.Space ℝ)
    (J : ProbabilityMeasure Joining.Space)
    (hs : (J : Measure Joining.Space) (closure (Set.range (fun n => trajectory n x)))ᶜ = 0) :
    Tendsto (fun n => ∫ y, f (trim (levels n) x (lift (levels n) x y))
      ∂(J : Measure Joining.Space)) atTop (𝓝 (∫ y, f y ∂(J : Measure Joining.Space))) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) ?_
    (integrable_const _) (fun i => .of_forall fun y => f.norm_coe_le_norm _) ?_
  · intro n
    exact (f.continuous.comp ((cts_trim _ x).comp
      (show Continuous (lift (levels n) x) by unfold lift; fun_prop))).aestronglyMeasurable
  · have hm : ∀ᵐ y ∂(J : Measure Joining.Space), y ∈ closure (Set.range (fun n => trajectory n x)) :=
      ae_iff.mpr hs
    filter_upwards [hm] with y hy
    have hzero : y 0 = x := by
      have hcl : IsClosed {w : Joining.Space | w 0 = x} :=
        isClosed_eq (continuous_apply 0) continuous_const
      refine closure_minimal ?_ hcl hy
      rintro _ ⟨k,rfl⟩
      simp [trajectory]
    apply (f.continuous.tendsto y).comp
    refine tendsto_pi_nhds.mpr fun v => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop v] with n hn
    by_cases hv : 1 < v
    · exact (trim_lift (levels n) (fun _ h => (mem_Ioc.mp h).1) x y v
        (mem_Ioc.mpr ⟨hv,hn⟩)).symm
    · rcases (show v = 0 ∨ v = 1 by omega) with rfl|rfl
      · simp [trim,levels,hzero]
      · rfl

end PairProjection

open PairProjection
local instance : BorelSpace Space := Pi.borelSpace (X := fun _ : ℕ => Symbolic)

/-- Unique ergodicity of the two-parameter action for all finite lists of speeds already
identifies the invariant law of the simultaneous infinite trajectory. -/
theorem trajectory_of_pairs (A : Set ℕ)
    (h : ∀ (S : Finset ℕ), (∀ v ∈ S, 1 < v) →
      ContinuousComparison.UniqueOnOrbit symbolicShift 1
        (fun i : Fin S.card => (S.equivFin.symm i).val - 1) (symbolicOrbit A 0)) :
    UniqueTrajectory A := by
  intro J K hj hk hi ht
  let x := symbolicOrbit A 0
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  refine tendsto_nhds_unique (restore x f J hj)
    ((restore x f K hk).congr' (.of_forall fun n => ?_))
  let S := levels n
  obtain ⟨c,hc⟩ := finite_mean S x (h S (fun _ hz => (mem_Ioc.mp hz).1)) f
  exact (finite_integral S x f K hk ht hc).trans (finite_integral S x f J hj hi hc).symm

end
end BLMS.Joining

/-!
# The density results for uniquely ergodic orbit closures

Here uniqueness is required on the specified product orbit closures.
For a general symbolic sequence these assumptions need not hold.
-/
namespace BLMS
open Filter Finset MeasureTheory Topology Endpoint Joining
open scoped Classical
noncomputable section

def UniqueOrbits (A : Set ℕ) : Prop :=
  ∀ (a : ℕ) (S : Finset ℕ), 0 < a → (∀ v ∈ S, a < v) →
      ContinuousComparison.UniqueOnOrbit symbolicShift a
        (fun i : Fin S.card => (S.equivFin.symm i).val - a) (symbolicOrbit A 0)

theorem returns_of_unique {A : Set ℕ} (h : UniqueOrbits A) (J : ProbabilityMeasure Space)
    (hJ : MeasurePreserving Joining.shift (J : Measure Space) J)
    (he : Empirical A J) (L b t : ℕ) (hb : 0 < b) :
    ∀ᵐ y ∂(J : Measure Space), Nonempty (ReturnData A L t (Joining.array L b t y)) := by
  apply returns_of_tests A J L b t hb
  intro S U _ hS hU
  have ha := Nat.mul_pos hb (Nat.factorial_pos L)
  have hlen : Tendsto (fun N : ℕ => N - 0) atTop atTop := by
    simp only [Nat.sub_zero]
    exact tendsto_id
  refine tests_of_corr (l := fun _ => 0) (r := id) hJ ha hS hU hlen ?_
  intro F hF
  exact observed_sub_corr A J _ S hS U hU F hF _ _ hlen (h _ S ha hS) he

theorem kernels_of_unique {A : Set ℕ} {δ : ℝ} (h : UniqueOrbits A)
    (ha : HasDensity A δ) : Kernels A δ := by
  obtain ⟨μ,hμ,hp,hs,hm⟩ := symbolic_marginals ha
  let ν : ProbabilityMeasure Symbolic := ⟨μ,hμ⟩
  obtain ⟨J,hmar,hJ,he⟩ := empirical_of_unique A ν
    (trajectory_of_pairs A (fun S hS => h 1 S one_pos hS)) hp hs
  intro L M _ _ ε hε
  let β := fun b t => J.map (Joining.row L b t)
  refine ⟨Mix.period L M,β,Mix.period_pos L M,?_,?_⟩
  · intro b hb hbM d hd hdL
    have hw := Mix.period_dvd hb hbM hd hdL
    have hv := Nat.mul_pos hb (Nat.div_pos
      (Nat.le_of_dvd (Nat.factorial_pos L) (Nat.dvd_factorial hd hdL)) hd)
    have ht := hm _ _ _ hv hd (Mix.period_pos L M) hw
    have eq (t : ℕ) : (β b t : Measure Sample).real (hit d) =
        (b * (L.factorial / d) : ℕ) * μ.real (clock (b * (L.factorial / d)) ∩ colourAt d t) :=
      Joining.marginal hmar L b d t hb hd hdL
    simp only [eq,ht,sub_self,abs_zero]
    exact hε.le
  · intro b hb hbM t
    refine ⟨J.map (Joining.array L b t),
      Joining.array_ae J L b t _ (returns_of_unique h J hJ he L b t hb),?_⟩
    intro a d ha hd hl diag
    have hper := Mix.period_reduce (β (b*(a+d))) hb hbM (Nat.add_pos_left ha _) hl
      (Joining.periodic hJ (Joining.support hmar hs) L _ (by positivity)) t
    rw [hper]
    exact Joining.row_test J L b t a d hl diag

theorem rows_of_unique {A : Set ℕ} {δ : ℝ} (h : UniqueOrbits A)
    (ha : HasDensity A δ) : RowModels A δ :=
  rows_of_laws (laws_of_kernels (kernels_of_unique h ha))

theorem theorem_1_2_unique_shifts {A : Set ℕ} (hj : UniqueOrbits A) {δ : ℝ} (ha : HasDensity A δ)
    (q : ℕ) (hq : 0 < q) (diag : Bool) (hδ : if diag then 1/2 < δ else 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop, Many η (Multipliers A diag q N η) := by
  cases diag
  · exact multipliers_off hδ (rows_of_unique hj ha) q hq
  · exact multipliers_full hδ (rows_of_unique hj ha) q hq

theorem theorem_1_3_unique_shifts {A : Set ℕ} (hj : UniqueOrbits A) {δ : ℝ}
    (ha : HasDensity A δ) (hδ : 1/3 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ H₀ : ℕ, 0 < H₀ ∧ ∀ H N : ℕ, H₀ ≤ H → H ≤ N →
      Many η (WeightedPairs A H N η) :=
  rectangular hδ (rows_of_unique hj ha)

theorem theorem_1_3_uniform_unique_shifts {δ : ℝ} (hδ : 1/3 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ A : Set ℕ, UniqueOrbits A → HasDensity A δ → Many η (WeightedPairs A N N η) := by
  obtain ⟨η,hη,n,hn,h⟩ := square hδ
  exact ⟨η,hη,n,hn, fun N hN A hj hA => h N hN A (rows_of_unique hj hA)⟩

/-- The existence of the density limit need not be assumed separately. -/
theorem density_results_of_unique (A : Set ℕ) (hu : UniqueOrbits A) :
    (∀ q : ℕ, 0 < q → ∀ diag : Bool,
      (if diag then 1/2 < banachLogDensity A else 0 < banachLogDensity A) →
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop, Many η (Multipliers A diag q N η)) ∧
    (1/3 < banachLogDensity A →
      ∃ η : ℝ, 0 < η ∧ ∃ H₀ : ℕ, 0 < H₀ ∧ ∀ H N : ℕ, H₀ ≤ H → H ≤ N →
        Many η (WeightedPairs A H N η)) :=
  ⟨theorem_1_2_unique_shifts hu (hasDensity_banachLogDensity A),
    theorem_1_3_unique_shifts hu (hasDensity_banachLogDensity A)⟩

end
end BLMS


/-!
# Weighted Host–Kra estimates and replacement of observables

The interval van der Corput inequality, seminorm laws and weighted estimate
are from the earlier formalisation WeightedSumsets_Complete.lean. The last
section gives finite telescoping and replacement over natural intervals
with arbitrary left endpoints.
-/

/-! ## Van Der Corput -/

namespace Weighted

open Finset Filter
open scoped Topology InnerProductSpace

/-! Interval van der Corput inequality in a real inner product space.
The translates cost at most twice the displacement, independent of the
left endpoint. No completeness or stationarity assumption is needed. -/

private theorem vdc_translate {V : Type*} [NormedAddCommGroup V] (v : ℤ → V)
    (hv : ∀ n, ‖v n‖ ≤ 1) (l r : ℤ) (hl : l ≤ r) (j : ℕ) :
    ‖(∑ n ∈ Ico l r, v (n+j)) - ∑ n ∈ Ico l r, v n‖ ≤ 2*(j:ℝ) := by
  have join (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
      (∑ n ∈ Ico a b, v n) + ∑ n ∈ Ico b c, v n = ∑ n ∈ Ico a c, v n := by
    rw [← sum_union (Ico_disjoint_Ico_consecutive a b c), Ico_union_Ico_eq_Ico hab hbc]
  have ends (x : ℤ) : ‖∑ n ∈ Ico x (x+j), v n‖ ≤ (j:ℝ) := by
    apply (norm_sum_le_of_le _ (n := fun _ => (1:ℝ)) (fun i _ => hv i)).trans
    simp [Int.card_Ico]
  rw [sum_Ico_add']
  have he : (∑ n ∈ Ico (l+j) (r+j), v n) - ∑ n ∈ Ico l r, v n =
      (∑ n ∈ Ico r (r+j), v n) - ∑ n ∈ Ico l (l+j), v n := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm, join l (l+j) (r+j) (by omega) (by omega),
      add_comm (∑ n ∈ Ico r (r+j), v n), join l r (r+j) hl (by omega)]
  rw [he,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (ends r) (ends l))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
private theorem vdc_cauchy (f : ℤ → H) (F : Finset ℤ) :
    ‖∑ n ∈ F, f n‖^2 ≤ (F.card:ℝ) * ∑ n ∈ F, ‖f n‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le F f) 2).trans
  simpa using sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℝ)) (fun n => ‖f n‖)

private theorem vdc_average_shift (v : ℤ → H) (hv : ∀ n, ‖v n‖ ≤ 1)
    (l r : ℤ) (hl : l ≤ r) (K : ℕ) :
    (K:ℝ) * ‖∑ n ∈ Ico l r, v n‖ ≤
      2 * (K:ℝ)^2 + ‖∑ n ∈ Ico l r, ∑ i ∈ range K, v (n+i)‖ := by
  let S := ∑ n ∈ Ico l r, v n
  let T (i : ℕ) := ∑ n ∈ Ico l r, v (n+i)
  have ht : ‖(∑ i ∈ range K, T i) - K • S‖ ≤ 2*(K:ℝ)^2 := by
    have h0 : (∑ _i ∈ range K, S) = K • S := by simp
    rw [← h0, ← sum_sub_distrib]
    apply (norm_sum_le_of_le _ (n := fun _ => 2*(K:ℝ)) ?_).trans
    · simp only [sum_const,card_range,nsmul_eq_mul]
      exact le_of_eq (by ring)
    intro i hi
    exact (vdc_translate v hv l r hl i).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_range.mp hi).le) (by norm_num))
  have hh := (norm_le_norm_sub_add (K • S) (∑ i ∈ range K, T i))
  rw [norm_sub_rev,← Nat.cast_smul_eq_nsmul ℝ K S,norm_smul,Real.norm_natCast] at hh
  rw [← Nat.cast_smul_eq_nsmul ℝ K S] at ht
  rw [sum_comm (s := Ico l r)]
  exact hh.trans (add_le_add_left ht _)

private theorem vdc_corr (v : ℤ → H) (hv : ∀ n, ‖v n‖ ≤ 1)
    (l r : ℤ) (hl : l ≤ r) (i j : ℕ) (hj : j < i) :
    (∑ n ∈ Ico l r, ⟪v (n+j), v (n+i)⟫_ℝ) ≤
    |∑ n ∈ Ico l r, ⟪v (n+(↑(i-j):ℤ)), v n⟫_ℝ| + 2*(j:ℝ) := by
  let g (n : ℤ) := ⟪v (n+(↑(i-j):ℤ)), v n⟫_ℝ
  have h (n : ℤ) : ‖g n‖ ≤ 1 := by
    apply (norm_inner_le_norm _ _).trans
    exact (mul_le_mul (hv _) (hv _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have ht := vdc_translate g h l r hl j
  have he (n : ℤ) : g (n+j) = ⟪v (n+j), v (n+i)⟫_ℝ := by
    unfold g
    rw [show n+(j:ℤ)+(↑(i-j):ℤ) = n+i by omega,real_inner_comm]
  simp only [Real.norm_eq_abs,he,abs_le] at ht
  change _ ≤ |∑ n ∈ Ico l r, g n| + _
  linarith [le_abs_self (∑ n ∈ Ico l r, g n)]

private theorem vdc_energy (v : ℤ → H) (hv : ∀ n, ‖v n‖ ≤ 1)
    (F : Finset ℤ) (K : ℕ) (d : ℕ → ℝ)
    (hd : ∀ h ∈ Ioc 0 K, 0 ≤ d h)
    (hpair : ∀ i < K, ∀ j < i, (∑ n ∈ F, ⟪v (n+j), v (n+i)⟫_ℝ) ≤ d (i-j)) :
    (∑ n ∈ F, ‖∑ i ∈ range K, v (n+i)‖^2) ≤
      (K:ℝ) * ((F.card:ℝ) + 2 * ∑ h ∈ Ioc 0 K, d h) := by
  have hcross (i : ℕ) (hi : i < K) :
      (∑ n ∈ F, ⟪∑ j ∈ range i, v (n+j), v (n+i)⟫_ℝ) ≤ ∑ h ∈ Ioc 0 K, d h := by
    simp_rw [sum_inner]
    rw [sum_comm]
    apply (sum_le_sum (fun j hj => hpair i hi j (mem_range.mp hj))).trans
    have hinj : Set.InjOn (fun j => i-j) (range i : Finset ℕ) := by
      intro a ha b hb he
      simp only [SetLike.mem_coe,mem_range] at ha hb
      change i-a = i-b at he
      omega
    rw [← sum_image (f := d) hinj]
    apply sum_le_sum_of_subset_of_nonneg _ (fun h hh _ => hd h hh)
    intro h hh
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hh
    rw [mem_range] at hj
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  suffices ∀ m : ℕ, m ≤ K → (∑ n ∈ F, ‖∑ i ∈ range m, v (n+i)‖^2) ≤
      (m:ℝ) * ((F.card:ℝ) + 2 * ∑ h ∈ Ioc 0 K, d h) from this K le_rfl
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro hm
    have hdg : (∑ n ∈ F, ‖v (n+m)‖^2) ≤ (F.card:ℝ) := by
      simpa using (sum_le_sum (s := F) (fun n _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hv (n+m)) 2))
    simp only [sum_range_succ,norm_add_sq_real,sum_add_distrib,← mul_sum, Nat.cast_succ]
    linarith [ih (by omega),hcross m hm]

private theorem vdc_finite (v : ℤ → H) (hv : ∀ n, ‖v n‖ ≤ 1)
    (l r : ℤ) (hl : l < r) (K : ℕ) (hk : 0 < (K:ℝ)) (c : ℕ → ℝ)
    (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) (hbig : 1 ≤ (K:ℝ)*δ)
    (hboundary : 2*(K:ℝ) ≤ ((Ico l r).card:ℝ)*δ)
    (hc : ∀ h ∈ Ioc 0 K, |∑ n ∈ Ico l r, ⟪v (n+(h:ℤ)), v n⟫_ℝ| /
      ((Ico l r).card:ℝ) ≤ c h + δ)
    (hmean : (∑ h ∈ Ioc 0 K, c h) / (K:ℝ) ≤ C + δ) :
    ‖∑ n ∈ Ico l r, v n‖ / ((Ico l r).card:ℝ) ≤ Real.sqrt (2*C + 7*δ) + δ := by
  let F := Ico l r
  let M := (F.card:ℝ)
  have hm : 0 < M := by unfold M F; exact_mod_cast card_pos.mpr (nonempty_Ico.mpr hl)
  let d (h : ℕ) := (c h + 2*δ)*M
  have hd (h : ℕ) (hh : h ∈ Ioc 0 K) : 0 ≤ d h := by
    have h₁ : 0 ≤ c h + δ := (div_nonneg (abs_nonneg _) hm.le).trans (hc h hh)
    exact mul_nonneg (by linarith) hm.le
  have hpair (i : ℕ) (hi : i < K) (j : ℕ) (hj : j < i) :
      (∑ n ∈ F, ⟪v (n+j), v (n+i)⟫_ℝ) ≤ d (i-j) := by
    apply (vdc_corr v hv l r hl.le i j hj).trans
    have hcor := (div_le_iff₀ hm).mp (hc (i-j) (mem_Ioc.mpr ⟨by omega,by omega⟩))
    have hb : 2*(j:ℝ) ≤ M*δ := le_trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (hj.trans hi).le) (by norm_num)) hboundary
    unfold d
    linarith
  have hsum : (∑ h ∈ Ioc 0 K, d h) ≤ (K:ℝ) * (C + 3*δ) * M := by
    unfold d
    rw [← sum_mul,sum_add_distrib,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [(div_le_iff₀ hk).mp hmean]) hm.le
  have hcoeff : M + 2 * ∑ h ∈ Ioc 0 K, d h ≤ (K:ℝ)*M*(2*C+7*δ) := by
    linarith [mul_le_mul_of_nonneg_left hbig hm.le]
  let S (n : ℤ) := ∑ i ∈ range K, v (n+i)
  have hbound : ‖∑ n ∈ F, S n‖ ≤ (K:ℝ)*M*Real.sqrt (2*C + 7*δ) := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ M * ∑ n ∈ F, ‖S n‖^2 := vdc_cauchy S F
      _ ≤ M * ((K:ℝ)*(M + 2 * ∑ h ∈ Ioc 0 K, d h)) :=
        mul_le_mul_of_nonneg_left (vdc_energy v hv F K d hd hpair) hm.le
      _ ≤ M * ((K:ℝ)*((K:ℝ)*M*(2*C+7*δ))) := by gcongr
      _ = _ := by rw [mul_pow,Real.sq_sqrt (by positivity)]; ring
  apply (div_le_iff₀ hm).mpr
  apply le_of_mul_le_mul_left _ hk
  apply (vdc_average_shift v hv l r hl.le K).trans
  have hb : 2*(K:ℝ)^2 ≤ (K:ℝ)*(M*δ) := by
    convert mul_le_mul_of_nonneg_left hboundary hk.le using 1
    ring
  exact (add_le_add hb hbound).trans_eq (by ring)

/-- Hilbert van der Corput with an upper bound C for the Cesàro upper
mean of absolute lag correlations. The intervals need not start at zero.
The conclusion gives the constant √(2C), in particular zero when C = 0. -/
theorem van_der_corput (v : ℤ → H) (hv : ∀ n, ‖v n‖ ≤ 1) (l r : ℕ → ℤ)
    (hlen : Tendsto (fun N => (Finset.Ico (l N) (r N)).card) atTop atTop)
    (c : ℕ → ℝ)
    (hc : ∀ h : ℕ, 0 < h → ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
      |∑ n ∈ Finset.Ico (l N) (r N), ⟪v (n+h), v n⟫_ℝ| /
        ((Finset.Ico (l N) (r N)).card : ℝ) ≤ c h + ε)
    (C : ℝ) (hC : 0 ≤ C)
    (hmean : ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop,
      (∑ h ∈ Finset.Ioc 0 K, c h) / (K:ℝ) ≤ C + ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ‖∑ n ∈ Finset.Ico (l N) (r N), v n‖ /
      ((Finset.Ico (l N) (r N)).card : ℝ) ≤ Real.sqrt (2*C) + ε := by
  intro ε hε
  let δ := min (ε^2 / 28) (ε / 2)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd₁ : δ ≤ ε^2 / 28 := min_le_left _ _
  have hd₂ : δ ≤ ε / 2 := min_le_right _ _
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨K,⟨hk, hbig⟩,havg⟩ := (((eventually_gt_atTop (0:ℕ)).and
    (ht.eventually (eventually_ge_atTop (1/δ)))).and (hmean δ hδ)).exists
  have hk' : 0 < (K:ℝ) := by exact_mod_cast hk
  have hcorr : ∀ᶠ N in atTop, ∀ h ∈ Ioc 0 K,
      |∑ n ∈ Ico (l N) (r N), ⟪v (n+h), v n⟫_ℝ| /
        ((Ico (l N) (r N)).card : ℝ) ≤ c h + δ :=
    (eventually_all_finset _).mpr (fun h hh => hc h (mem_Ioc.mp hh).1 δ hδ)
  filter_upwards [hcorr, hlen.eventually (eventually_gt_atTop 0),
    (ht.comp hlen).eventually (eventually_ge_atTop (2*(K:ℝ)/δ))] with N hco hlen' hb
  have hlt := nonempty_Ico.mp (card_pos.mp hlen')
  apply (vdc_finite v hv (l N) (r N) hlt K hk' c C δ hC hδ
    ((div_le_iff₀ hδ).mp hbig) ((div_le_iff₀ hδ).mp hb) hco havg).trans
  have hs : Real.sqrt (2*C + 7*δ) ≤ Real.sqrt (2*C) + ε/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity),add_sq,Real.sq_sqrt (by positivity)]
    linarith [mul_nonneg (Real.sqrt_nonneg (2*C)) hε.le]
  linarith

private theorem vdc_limsup (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) :
    0 ≤ limsup f atTop ∧ limsup f atTop ≤ 1 ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, f n ≤ limsup f atTop + δ := by
  have h1 : ∀ᶠ n in atTop, f n ≤ 1 := Eventually.of_forall (fun n => (hf n).2)
  have h2 := isBoundedUnder_of_eventually_le h1
  refine ⟨le_limsup_of_le h2 ?_, limsup_le_of_le
    (isCoboundedUnder_le_of_le atTop (fun n => (hf n).1)) h1, ?_⟩
  · intro b hb
    obtain ⟨n,hn⟩ := hb.exists
    exact (hf n).1.trans hn
  intro δ hδ
  exact (eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hδ) h2).mono (fun _ h => h.le)

/-- The double limsup inequality in the interval form. -/
theorem van_der_corput_limsup (v : ℤ → H) (hv : ∀ n, ‖v n‖ ≤ 1)
    (l r : ℕ → ℤ)
    (hlen : Tendsto (fun N => (Ico (l N) (r N)).card) atTop atTop) :
    limsup (fun N => (‖∑ n ∈ Ico (l N) (r N), v n‖ /
      ((Ico (l N) (r N)).card : ℝ))^2) atTop ≤
    2 * limsup (fun K : ℕ =>
      (∑ h ∈ Ioc 0 K, limsup (fun N =>
        |∑ n ∈ Ico (l N) (r N), ⟪v (n+h), v n⟫_ℝ| /
          ((Ico (l N) (r N)).card : ℝ)) atTop) / (K:ℝ)) atTop := by
  let F (n : ℕ) := Ico (l n) (r n)
  let g (h N : ℕ) := |∑ n ∈ F N, ⟪v (n+h), v n⟫_ℝ| / ((F N).card:ℝ)
  let c (h : ℕ) := limsup (g h) atTop
  have hg (h N : ℕ) : 0 ≤ g h N ∧ g h N ≤ 1 := by
    unfold g
    refine ⟨by positivity,div_le_one_of_le₀ ?_ (by positivity)⟩
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_card_nsmul _ _ (1:ℝ) ?_).trans
    · simp
    intro n _
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hv _) (hv _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hc (h : ℕ) := vdc_limsup (g h) (hg h)
  let d (K : ℕ) := (∑ h ∈ Ioc 0 K, c h) / (K:ℝ)
  let C := limsup d atTop
  have hd (K : ℕ) : 0 ≤ d K ∧ d K ≤ 1 := by
    unfold d
    refine ⟨div_nonneg (sum_nonneg (fun h _ => (hc h).1)) (by positivity),
      div_le_one_of_le₀ ?_ (by positivity)⟩
    simpa [Nat.card_Ioc] using sum_le_card_nsmul (Ioc 0 K) c (1:ℝ) (fun h _ => (hc h).2.1)
  have hC := vdc_limsup d hd
  let u (N : ℕ) := ‖∑ n ∈ F N, v n‖ / ((F N).card:ℝ)
  have hu : ∀ δ : ℝ, 0 < δ → ∀ᶠ N in atTop, u N ≤ Real.sqrt (2*C) + δ :=
    van_der_corput v hv l r hlen c (fun h _ => (hc h).2.2) C hC.1 hC.2.2
  change limsup (fun N => (u N)^2) atTop ≤ 2*C
  apply le_of_forall_pos_le_add
  intro ε hε
  have hlt : Real.sqrt (2*C) < Real.sqrt (2*C+ε) :=
    Real.sqrt_lt_sqrt (mul_nonneg (by norm_num) hC.1) (by linarith)
  apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop (fun n => sq_nonneg (u n)))
  filter_upwards [hu _ (sub_pos.mpr hlt)] with n hn
  rw [add_sub_cancel] at hn
  exact (pow_le_pow_left₀ (by unfold u; positivity) hn 2).trans_eq
    (Real.sq_sqrt ((mul_nonneg (by norm_num) hC.1).trans (le_add_of_nonneg_right hε.le)))

end Weighted

/-! ## Weighted Estimate -/

namespace Weighted.HostKra
open Filter MeasureTheory Finset
open scoped InnerProductSpace Topology
noncomputable section

/-- Real measurable observables with pointwise absolute value at most one. -/
structure Obs (X : Type*) [MeasurableSpace X] where
  val : X → ℝ
  meas : Measurable val
  bound : ∀ x, |val x| ≤ 1

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {ι : Type*}

instance : CoeFun (Obs X) (fun _ => X → ℝ) := ⟨Obs.val⟩

structure Action (μ : Measure X) where
  op : ℤ → (X ≃ᵐ X)
  preserve : ∀ n, MeasurePreserving (op n) μ μ
  zero : ∀ x, op 0 x = x
  add : ∀ m n x, op (m+n) x = op m (op n x)

variable (T : Action μ)

def shift (n : ℤ) (f : Obs X) : Obs X :=
  ⟨fun x => f (T.op n x), f.meas.comp (T.preserve n).measurable, fun _ => f.bound _⟩

def diff (n : ℤ) (f : Obs X) : Obs X :=
  ⟨fun x => f x * f (T.op n x), f.meas.mul (shift T n f).meas, fun x => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (f.bound _)).trans (f.bound _)⟩

/-- Abstract seminorm input. Only nonnegativity, the integral bound at order
one, translation invariance, and the usual positive-lag recursion are needed. -/
structure Laws (u : ℕ → Obs X → ℝ) : Prop where
  nonneg : ∀ j f, 0 ≤ u j f
  base : ∀ f, |∫ x, (f : Obs X) x ∂μ| ≤ u 1 f
  invariant : ∀ j n f, u j (shift T n f) = u j f
  recursion : ∀ j : ℕ, 0 < j → ∀ f : Obs X, Tendsto
    (fun K : ℕ => (∑ h ∈ Ioc 0 K, (u j (diff T h f))^(2^j)) / K)
      atTop (𝓝 ((u (j+1) f)^(2^(j+1))))

variable (μ) in
def vec (f : Obs X) : Lp ℝ 2 μ :=
  (MemLp.of_bound f.meas.aestronglyMeasurable 1 (Eventually.of_forall
    (fun x => by rw [Real.norm_eq_abs]; exact f.bound x)) : MemLp f.val 2 μ).toLp f.val

theorem vec_inner (f g : Obs X) :
    ⟪vec μ f, vec μ g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have hf : (vec μ f : X → ℝ) =ᵐ[μ] f.val := MemLp.coeFn_toLp _
  have hg : (vec μ g : X → ℝ) =ᵐ[μ] g.val := MemLp.coeFn_toLp _
  filter_upwards [hf, hg] with x hx hy
  rw [Real.inner_apply, hx, hy]

theorem vec_bound (f : Obs X) : ‖vec μ f‖ ≤ 1 := by
  have h : ‖vec μ f‖^2 ≤ (1:ℝ) := by
    rw [← real_inner_self_eq_norm_sq, vec_inner]
    have hi : Integrable (fun x => f x * f x) μ := by
      refine Integrable.of_bound (f.meas.mul f.meas).aestronglyMeasurable 1 ?_
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (f.bound _)).trans (f.bound _)
    have hle := integral_mono hi (integrable_const (1:ℝ)) (fun x => by
      change f x * f x ≤ (1 : ℝ)
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (f.bound _)).trans (f.bound _)))
    simpa using hle
  nlinarith

def row (S : Finset ι) (c : ι → ℤ) (g : ι → Obs X) (n : ℤ) : Obs X :=
  ⟨fun x => ∏ i ∈ S, g i (T.op (c i * n) x),
    S.measurable_prod (fun i _ => (shift T (c i * n) (g i)).meas),
    fun x => by
      rw [abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => (g i).bound _)⟩

def terms (S : Finset ι) (c : ι → ℤ) (g : ι → Obs X) (b : ℤ → ℝ) (n : ℤ) :
    Lp ℝ 2 μ := b n • vec μ (row T S c g n)

def dObs (c : ι → ℤ) (g : ι → Obs X) (h : ℕ) (i : ι) := diff T (c i * h) (g i)

def dWeight (b : ℤ → ℝ) (h : ℕ) (n : ℤ) := b (n + h) * b n

private theorem dWeight_bound {b : ℤ → ℝ} (hb : ∀ n, |b n| ≤ 1) (h : ℕ) :
    ∀ n, |dWeight b h n| ≤ 1 := by
  intro n
  rw [dWeight, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hb _)).trans (hb _)

theorem lag [DecidableEq ι] (S : Finset ι) (c : ι → ℤ) (g : ι → Obs X)
    (b : ℤ → ℝ) (h : ℕ) (n : ℤ) {j : ι} (hj : j ∈ S) :
    ⟪terms T S c g b (n+h), terms T S c g b n⟫_ℝ =
    ⟪terms T (S.erase j) (fun i => c i - c j) (dObs T c g h) (dWeight b h) n,
      vec μ (dObs T c g h j)⟫_ℝ := by
  unfold terms
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, vec_inner, vec_inner,
    dWeight, mul_assoc]
  congr 2
  rw [← (T.preserve (-(c j * n))).integral_comp']
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  let p (i : ι) := dObs T c g h i (T.op ((c i - c j) * n) x)
  change (∏ i ∈ S, g i (T.op (c i * (n+h)) (T.op (-(c j * n)) x))) *
    (∏ i ∈ S, g i (T.op (c i * n) (T.op (-(c j * n)) x))) =
    (∏ i ∈ S.erase j, p i) * dObs T c g h j x
  rw [← prod_mul_distrib, show dObs T c g h j x = p j by simp [p, T.zero],
    prod_erase_mul _ _ hj]
  apply prod_congr rfl
  intro i _
  change _ = g i (T.op ((c i - c j) * n) x) *
    g i (T.op (c i * h) (T.op ((c i - c j) * n) x))
  rw [← T.add, ← T.add, ← T.add, mul_comm (g i _)]
  ring_nf

variable {u : ℕ → Obs X → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem diff_symm (hu : Laws T u) (j : ℕ) (f : Obs X) (n : ℤ) :
    u j (diff T (-n) f) = u j (diff T n f) := by
  have he : diff T (-n) f = shift T (-n) (diff T n f) := by
    have hv : (diff T (-n) f).val = (shift T (-n) (diff T n f)).val := by
      funext x
      change f x * f (T.op (-n) x) = f (T.op (-n) x) * f (T.op n (T.op (-n) x))
      rw [← T.add, add_neg_cancel, T.zero, mul_comm]
    exact Obs.mk.injEq .. |>.mpr hv
  rw [he, hu.invariant]

private theorem avg_pow (q K : ℕ) (hK : 0 < K) (f : ℕ → ℝ) (hf : ∀ h, 0 ≤ f h) :
    ((∑ h ∈ Ioc 0 K, f h) / K)^q ≤ (∑ h ∈ Ioc 0 K, f h ^ q) / K := by
  have hw : ∑ _h ∈ Ioc 0 K, (K : ℝ)⁻¹ = 1 := by
    simp [Nat.card_Ioc, hK.ne']
  have ha := (convexOn_pow (𝕜 := ℝ) q).map_sum_le (w := fun _ => (K : ℝ)⁻¹)
    (p := f) (fun _ _ => by positivity) hw (fun h _ => hf h)
  simpa only [smul_eq_mul, ← div_eq_inv_mul, Finset.sum_div] using ha

omit [IsProbabilityMeasure μ] in
/-- Jensen and the positive-lag recursion. Filling in the omitted lags
costs at most |c|, including when the speed is negative. -/
theorem lag_mean (hu : Laws T u) (j : ℕ) (hj : 0 < j) (f : Obs X)
    (c : ℤ) (hc : c ≠ 0) (D : ℝ) (hD : 0 < D) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, (∑ h ∈ Ioc 0 K, D * u j (diff T (c * h) f)) / K ≤
      D * c.natAbs * (u (j+1) f)^2 + ε := by
  let m := c.natAbs
  let w (n : ℕ) := u j (diff T n f)
  let F (h : ℕ) := u j (diff T (c * h) f)
  let a := u (j+1) f
  let q := 2^j
  have hq : q ≠ 0 := by unfold q; positivity
  have hm : 0 < m := Int.natAbs_pos.mpr hc
  have he (h : ℕ) : F h = w (m*h) := by
    unfold F w m
    rw [Nat.cast_mul]
    rcases Int.natAbs_eq c with h' | h'
    · exact congrArg (fun z => u j (diff T (z * h) f)) h'
    · exact (congrArg (fun z => u j (diff T (z * h) f)) h').trans (by
        rw [neg_mul, diff_symm T hu])
  have ha : Tendsto (fun K : ℕ => (∑ h ∈ Ioc 0 (m*K), w h ^ q) / ((m*K : ℕ) : ℝ))
      atTop (𝓝 ((a^2)^q)) := by
    rw [← pow_mul, show 2*q = 2^(j+1) by unfold q; rw [pow_succ, mul_comm]]
    exact (hu.recursion j hj f).comp
      (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hm) tendsto_id)
  have hs : (a^2)^q < (a^2 + ε / (D*m))^q :=
    pow_lt_pow_left₀ (lt_add_of_pos_right _ (by positivity)) (sq_nonneg _) hq
  filter_upwards [ha.eventually_lt_const hs, eventually_gt_atTop 0] with K hk hK
  have hsum : (∑ h ∈ Ioc 0 K, F h ^ q) ≤ ∑ n ∈ Ioc 0 (m*K), w n ^ q := by
    have hinj : Function.Injective (fun h : ℕ => m*h) :=
      fun _ _ => Nat.eq_of_mul_eq_mul_left hm
    calc
      _ = ∑ n ∈ (Ioc 0 K).image (fun h => m*h), w n ^ q := by
        rw [sum_image hinj.injOn]
        simp_rw [he]
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg (hu.nonneg _ _) _)
        intro n hn
        obtain ⟨h, hh, rfl⟩ := mem_image.mp hn
        obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hh
        exact mem_Ioc.mpr ⟨Nat.mul_pos hm h₁, Nat.mul_le_mul_left m h₂⟩
  let z := a^2 + ε / (D*m)
  have hz : 0 < z := by unfold z; positivity
  have hb : (∑ h ∈ Ioc 0 K, F h) / (K:ℝ) ≤ (m:ℝ)*z := by
    have hn : 0 ≤ (∑ h ∈ Ioc 0 K, F h) / (K:ℝ) :=
      div_nonneg (sum_nonneg fun _ _ => hu.nonneg _ _) (Nat.cast_nonneg _)
    apply (pow_le_pow_iff_left₀ hn (by positivity) hq).mp
    calc
      _ ≤ (∑ h ∈ Ioc 0 K, F h ^ q) / K := avg_pow q K hK F (fun _ => hu.nonneg _ _)
      _ ≤ (∑ n ∈ Ioc 0 (m*K), w n ^ q) / K := div_le_div_of_nonneg_right hsum (by positivity)
      _ = (m:ℝ)*((∑ n ∈ Ioc 0 (m*K), w n ^ q) / ((m*K : ℕ) : ℝ)) := by
        rw [Nat.cast_mul]
        field_simp
      _ ≤ (m:ℝ)*z^q := mul_le_mul_of_nonneg_left hk.le (by positivity)
      _ ≤ _ := by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_self_pow₀ (by exact_mod_cast hm : (1:ℝ) ≤ m) hq
  change (∑ h ∈ Ioc 0 K, D * F h) / K ≤ D * m * a^2 + ε
  rw [← mul_sum, mul_div_assoc]
  apply (mul_le_mul_of_nonneg_left hb hD.le).trans
  unfold z
  exact le_of_eq (by field_simp)

variable (l r : ℕ → ℤ)
  (hlen : Tendsto (fun N => (Finset.Ico (l N) (r N)).card) atTop atTop)

/-- Upper bound on a normalized Hilbert sum. The constant is chosen before
the observable family and the weights. -/
def Estimate (A : ℝ) (S : Finset ι) (c : ι → ℤ) (i : ι) (u : ℕ → Obs X → ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ D ≤ 2*A ∧ ∀ (g : ι → Obs X) (b : ℤ → ℝ), (∀ n, |b n| ≤ 1) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
      ‖∑ n ∈ Ico (l N) (r N), terms T S c g b n‖ / ((Ico (l N) (r N)).card : ℝ) ≤
        D * u (S.card + 1) (g i) + ε

private theorem one_lag (hu : Laws T u) (c : ι → ℤ) (i : ι) (g : ι → Obs X)
    (b : ℤ → ℝ) (hb : ∀ n, |b n| ≤ 1) (h : ℕ) (J : Finset ℤ) :
    |∑ n ∈ J, ⟪terms T {i} c g b (n+h), terms T {i} c g b n⟫_ℝ| / (J.card : ℝ) ≤
    u 1 (dObs T c g h i) := by
  classical
  have hrow (n : ℤ) : |⟪terms T {i} c g b (n+h), terms T {i} c g b n⟫_ℝ| ≤
      u 1 (dObs T c g h i) := by
    rw [lag T _ c g b h n (mem_singleton_self i), terms, real_inner_smul_left, vec_inner, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (dWeight_bound hb h n)).trans ?_
    simpa [row] using hu.base (dObs T c g h i)
  by_cases hz : J.card = 0
  · simpa only [hz, Nat.cast_zero, div_zero] using hu.nonneg 1 (dObs T c g h i)
  apply (div_le_iff₀ (by positivity : (0:ℝ) < J.card)).mpr
  apply (abs_sum_le_sum_abs _ _).trans
  simpa [mul_comm] using sum_le_sum (s := J) (fun n _ => hrow n)

private theorem many_lag [DecidableEq ι] (S : Finset ι) (c : ι → ℤ)
    (g : ι → Obs X) (b : ℤ → ℝ) (h : ℕ) (J : Finset ℤ) {j : ι} (hj : j ∈ S) :
    |∑ n ∈ J, ⟪terms T S c g b (n+h), terms T S c g b n⟫_ℝ| ≤
      ‖∑ n ∈ J, terms T (S.erase j) (fun i => c i - c j) (dObs T c g h) (dWeight b h) n‖ := by
  simp_rw [fun n => lag T S c g b h n hj]
  rw [← sum_inner]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (vec_bound _))

include hlen in
/-- Weighted seminorm bound on arbitrary diverging intervals. The speeds
may have either sign. The bound holds with any one retained index. -/
theorem weighted_estimate (hu : Laws T u) (S : Finset ι) (c : ι → ℤ)
    (hc : ∀ j ∈ S, c j ≠ 0) (hdis : Set.InjOn c S) (i : ι) (hi : i ∈ S)
    (A : ℝ) (hone : 1 ≤ A) (ha₀ : ∀ j ∈ S, ((c j).natAbs : ℝ) ≤ A)
    (ha₁ : ∀ j ∈ S, ∀ k ∈ S, ((c j - c k).natAbs : ℝ) ≤ A) :
    Estimate T l r A S c i u := by
  classical
  induction S using Finset.strongInductionOn generalizing c with
  | _ S ih =>
    have hs : 0 < S.card := card_pos.mpr ⟨i,hi⟩
    have step : ∃ D : ℝ, 0 < D ∧ D ≤ 2*A ∧ ∀ (g : ι → Obs X) (b : ℤ → ℝ), (∀ n, |b n| ≤ 1) →
        ∀ h : ℕ, 0 < h → ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
          |∑ n ∈ Ico (l N) (r N), ⟪terms T S c g b (n+h), terms T S c g b n⟫_ℝ| /
          ((Ico (l N) (r N)).card : ℝ) ≤ D * u S.card (dObs T c g h i) + ε := by
      by_cases hj : ∃ j ∈ S, j ≠ i
      · obtain ⟨j,hj,hn⟩ := hj
        let a (x : ι) := c x - c j
        have ha (x : ι) (hx : x ∈ S.erase j) : a x ≠ 0 :=
          sub_ne_zero.mpr (fun he => (mem_erase.mp hx).1 (hdis (mem_of_mem_erase hx) hj he))
        have had : Set.InjOn a (S.erase j) := by
          intro x hx y hy he
          exact hdis (mem_of_mem_erase hx) (mem_of_mem_erase hy) (sub_left_inj.mp he)
        have ha₀' : ∀ x ∈ S.erase j, ((a x).natAbs : ℝ) ≤ A :=
          fun x hx => ha₁ x (mem_of_mem_erase hx) j hj
        have ha₁' : ∀ x ∈ S.erase j, ∀ y ∈ S.erase j, ((a x - a y).natAbs : ℝ) ≤ A := by
          intro x hx y hy
          rw [show a x - a y = c x - c y by unfold a; ring]
          exact ha₁ x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
        obtain ⟨D,hD,hDA,hest⟩ := ih (S.erase j) (erase_ssubset hj) a ha had
          (mem_erase.mpr ⟨hn.symm,hi⟩) ha₀' ha₁'
        refine ⟨D,hD,hDA,?_⟩
        intro g b hb h _ ε hε
        have hl := hest (dObs T c g h) (dWeight b h) (dWeight_bound hb h) ε hε
        rw [card_erase_of_mem hj, Nat.sub_add_cancel hs] at hl
        filter_upwards [hl] with N hN
        exact (div_le_div_of_nonneg_right (many_lag T S c g b h _ hj) (Nat.cast_nonneg _)).trans hN
      · have eq : S = {i} := eq_singleton_iff_unique_mem.mpr
          ⟨hi, fun x hx => by_contra fun h => hj ⟨x,hx,h⟩⟩
        subst S
        refine ⟨1,one_pos,by linarith,?_⟩
        intro g b hb h _ ε hε
        rw [card_singleton, one_mul]
        exact Eventually.of_forall fun N => (one_lag T hu c i g b hb h _).trans
          (le_add_of_nonneg_right hε.le)
    obtain ⟨D,hD,hDA,hstep⟩ := step
    have hm := Int.natAbs_pos.mpr (hc i hi)
    have hsize : Real.sqrt (2 * (D * (c i).natAbs)) ≤ 2*A := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by linarith, ?_⟩
      calc
        _ ≤ 2 * (2*A*A) := by gcongr; exact ha₀ i hi
        _ = (2*A)^2 := by ring
    refine ⟨Real.sqrt (2 * (D * (c i).natAbs)), by positivity, hsize, ?_⟩
    intro g b hb ε hε
    have hv (n : ℤ) : ‖terms T S c g b n‖ ≤ 1 := by
      rw [terms, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb n)).trans (vec_bound _)
    have hh := van_der_corput (terms T S c g b) hv l r hlen
      (fun h => D * u S.card (dObs T c g h i)) (hstep g b hb)
      (D * (c i).natAbs * (u (S.card + 1) (g i))^2) (by positivity)
      (lag_mean T hu S.card hs (g i) (c i) (hc i hi) D hD) ε hε
    rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq (hu.nonneg _ _)] at hh
    exact hh

/-- The genuine L²-valued interval average. -/
def mean (S : Finset ι) (c : ι → ℤ) (g : ι → Obs X) (b : ℤ → ℝ) (N : ℕ) : Lp ℝ 2 μ :=
  (((Ico (l N) (r N)).card : ℝ)⁻¹) • ∑ n ∈ Ico (l N) (r N), terms T S c g b n

theorem mean_norm (S : Finset ι) (c : ι → ℤ) (g : ι → Obs X) (b : ℤ → ℝ) (N : ℕ) :
    ‖mean T l r S c g b N‖ =
      ‖∑ n ∈ Ico (l N) (r N), terms T S c g b n‖ / ((Ico (l N) (r N)).card : ℝ) := by
  rw [mean, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]

include hlen in
private theorem estimate_explicit (hu : Laws T u) (S : Finset ι) (c : ι → ℤ)
    (hc : ∀ j ∈ S, c j ≠ 0) (hdis : Set.InjOn c S) (i : ι) (hi : i ∈ S) :
    Estimate T l r (2 * ((S.sup (fun j => (c j).natAbs) : ℕ) : ℝ)) S c i u := by
  let M := S.sup (fun j => (c j).natAbs)
  have hm (j : ι) (hj : j ∈ S) : (c j).natAbs ≤ M := le_sup (f := fun j => (c j).natAbs) hj
  have hp : 0 < M := lt_of_lt_of_le (Int.natAbs_pos.mpr (hc i hi)) (hm i hi)
  apply weighted_estimate T l r hlen hu S c hc hdis i hi
  · exact_mod_cast (show 1 ≤ 2*M by omega)
  · intro j hj
    exact_mod_cast (show (c j).natAbs ≤ 2*M by have := hm j hj; omega)
  · intro j hj k hk
    exact_mod_cast (show (c j - c k).natAbs ≤ 2*M by
      have := hm j hj
      have := hm k hk
      have := Int.natAbs_sub_le (c j) (c k)
      omega)

include hlen in
/-- Weighted estimate with the explicit admissible constant 4 max |cᵢ|. -/
theorem weighted_bound (hu : Laws T u) (S : Finset ι) (hne : S.Nonempty) (c : ι → ℤ)
    (hc : ∀ j ∈ S, c j ≠ 0) (hdis : Set.InjOn c S)
    (g : ι → Obs X) (b : ℤ → ℝ) (hb : ∀ n, |b n| ≤ 1) :
    limsup (fun N => ‖mean T l r S c g b N‖) atTop ≤
      4 * ((S.sup (fun j => (c j).natAbs) : ℕ) : ℝ) * S.inf' hne (fun i => u (S.card+1) (g i)) := by
  obtain ⟨i, hi, heq⟩ := exists_mem_eq_inf' hne (fun i => u (S.card+1) (g i))
  obtain ⟨D, _, hD, hest⟩ := estimate_explicit T l r hlen hu S c hc hdis i hi
  rw [heq]
  apply le_of_forall_pos_le_add
  intro ε hε
  apply limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _
    (x := (0:ℝ)) (Eventually.of_forall fun _ => norm_nonneg _))
  filter_upwards [hest g b hb ε hε] with N hN
  rw [mean_norm]
  exact hN.trans (add_le_add_left (mul_le_mul_of_nonneg_right (hD.trans_eq (by ring))
    (hu.nonneg _ _)) _)

include hlen in
/-- Null seminorm of one factor forces convergence to zero in L². -/
theorem weighted_null (hu : Laws T u) (S : Finset ι) (c : ι → ℤ)
    (hc : ∀ j ∈ S, c j ≠ 0) (hdis : Set.InjOn c S)
    (g : ι → Obs X) (b : ℤ → ℝ) (hb : ∀ n, |b n| ≤ 1)
    (i : ι) (hi : i ∈ S) (hz : u (S.card+1) (g i) = 0) :
    Tendsto (mean T l r S c g b) atTop (𝓝 0) := by
  obtain ⟨D, _, _, hest⟩ := estimate_explicit T l r hlen hu S c hc hdis i hi
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall fun _ =>
    lt_of_lt_of_le ha (norm_nonneg _), ?_⟩
  intro ε hε
  filter_upwards [hest g b hb (ε/2) (by positivity)] with N hN
  rw [mean_norm]
  rw [hz, mul_zero, zero_add] at hN
  exact hN.trans_lt (by linarith)

end
end Weighted.HostKra

/-! ## Cesàro limits of positive definite sequences -/

namespace Weighted.HostKra

open Filter Finset
open scoped Topology

/-- Positive definiteness of a real translation-invariant kernel. -/
def PD (a : ℤ → ℝ) : Prop :=
  (∀ n : ℤ, a (-n) = a n) ∧ ∀ (n : ℕ) (t : Fin n → ℤ) (c : Fin n → ℝ),
    0 ≤ ∑ i, ∑ j, c i * c j * a (t j - t i)

variable {a : ℤ → ℝ}

/-- A two-point test bounds every entry by its value at zero. -/
theorem PD.bound (ha : PD a) (r : ℤ) : |a r| ≤ a 0 := by
  have lo := ha.2 2 ![0,r] ![1,1]
  have hi := ha.2 2 ![0,r] ![1,-1]
  norm_num [Fin.sum_univ_two,ha.1] at lo hi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private def energy {n : ℕ} (a : ℤ → ℝ) (t : Fin n → ℤ) (c : Fin n → ℝ) :=
  ∑ i, ∑ j, c i * c j * a (t j - t i)

private def corr {n : ℕ} (a : ℤ → ℝ) (t : Fin n → ℤ) (c : Fin n → ℝ) (r : ℤ) :=
  ∑ i, c i * a (r - t i)

private def levels (a : ℤ → ℝ) : Set ℝ :=
  {p | ∃ (n : ℕ) (t : Fin n → ℤ) (c : Fin n → ℝ), ∑ i, c i = 1 ∧ energy a t c = p}

private theorem lev_ne (a : ℤ → ℝ) : (levels a).Nonempty :=
  ⟨a 0,1,fun _ => 0,fun _ => 1,by simp,by simp [energy]⟩

private theorem lev_pos (ha : PD a) (x : ℝ) (hx : x ∈ levels a) : 0 ≤ x := by
  obtain ⟨n,t,c,_,rfl⟩ := hx
  exact ha.2 n t c

private theorem lower_energy (ha : PD a) {n : ℕ} (t : Fin n → ℤ) (c : Fin n → ℝ) :
    sInf (levels a) * (∑ i, c i)^2 ≤ energy a t c := by
  by_cases h : ∑ i, c i = 0
  · rw [h,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact ha.2 n t c
  apply (le_div_iff₀ (sq_pos_of_ne_zero h)).mp
  apply csInf_le ⟨0,lev_pos ha⟩
  refine ⟨n,t,fun i => c i / (∑ i, c i),?_,?_⟩
  · rw [← sum_div,div_self h]
  · unfold energy
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    ring

private theorem perturb (ha : PD a) {n : ℕ} (t : Fin n → ℤ) (c : Fin n → ℝ)
    (hc : ∑ i, c i = 1) (r : ℤ) (d : ℝ) :
    sInf (levels a) * (d+1)^2 ≤
      energy a t c + 2*d*corr a t c r + d^2*a 0 := by
  let t' : Fin (n+1) → ℤ := Fin.cons r t
  let c' : Fin (n+1) → ℝ := Fin.cons d c
  have hsum : ∑ i, c' i = d+1 := by simp [c', Fin.sum_univ_succ, hc]
  have sym (i : Fin n) : a (t i - r) = a (r - t i) := by
    rw [← ha.1 (t i-r),neg_sub]
  have hl := lower_energy ha t' c'
  rw [hsum] at hl
  refine hl.trans_eq ?_
  unfold energy corr
  simp only [t',c',Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,sub_self,sym,sum_add_distrib]
  have h₁ : ∑ i, d * c i * a (r - t i) = d * ∑ i, c i * a (r - t i) := by
    simp only [mul_sum,mul_assoc]
  have h₂ : ∑ i, c i * d * a (r - t i) = d * ∑ i, c i * a (r - t i) := by
    simp only [mul_comm _ d,mul_sum,mul_assoc]
  rw [h₁,h₂]
  ring

/-- Approximation by an affine combination of translates, simultaneously
at every integer. The coefficients need not be nonnegative. -/
private theorem near_constant (ha : PD a) {ε : ℝ} (he : 0 < ε) :
    ∃ (n : ℕ) (t : Fin n → ℤ) (c : Fin n → ℝ), (∑ i, c i) = 1 ∧
      ∀ r, |corr a t c r - sInf (levels a)| < ε := by
  have h₀ := (abs_nonneg _).trans (ha.bound 0)
  have hb := le_csInf (lev_ne a) (lev_pos ha)
  let d := ε / (a 0 + 1)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d^2 * (a 0 + 1) = d * ε := by
    rw [sq,mul_assoc,show d * (a 0 + 1) = ε from div_mul_cancel₀ _ (by positivity)]
  obtain ⟨x,⟨n,t,c,hc,rfl⟩,hx⟩ := exists_lt_of_csInf_lt (lev_ne a)
    (lt_add_of_pos_right _ (sq_pos_of_pos hd))
  refine ⟨n,t,c,hc,fun r => abs_lt.mpr ⟨?_,?_⟩⟩
  · apply lt_of_mul_lt_mul_left _ hd.le
    nlinarith only [perturb ha t c hc r d, hx, hd', mul_nonneg hb (sq_nonneg d), mul_pos hd he]
  · apply lt_of_mul_lt_mul_left _ hd.le
    nlinarith only [perturb ha t c hc r (-d), hx, hd', mul_nonneg hb (sq_nonneg d), mul_pos hd he]

private noncomputable def av (a : ℤ → ℝ) (r : ℤ) (K : ℕ) : ℝ :=
  (∑ i ∈ Ioc 0 K, a ((i:ℤ) + r)) / K

private theorem step_shift (ha : PD a) (r : ℤ) :
    Tendsto (fun K => av a (r+1) K - av a r K) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero (fun _ => abs_nonneg _) _
    ((tendsto_const_nhds (x := 2*a 0)).div_atTop tendsto_natCast_atTop_atTop)
  intro K
  have hI : Ioc 0 K = Ico 1 (K+1) := by
    ext i
    simp only [mem_Ioc,mem_Ico]
    omega
  have eq : ∑ i ∈ Ioc 0 K, (a ((i:ℤ) + (r+1)) - a ((i:ℤ) + r)) =
      a ((K+1:ℕ) + r) - a (1+r) := by
    rw [hI]
    have ht := Finset.sum_Ico_sub (fun i : ℕ => a ((i:ℤ) + r)) (Nat.le_add_left 1 K)
    simpa only [Int.natCast_add,Int.natCast_one,add_right_comm (↑_ : ℤ) 1 r,add_assoc] using ht
  unfold av
  rw [← sub_div, ← sum_sub_distrib,eq,abs_div,abs_of_nonneg (by positivity : 0 ≤ (K:ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (abs_sub _ _).trans ((add_le_add (ha.bound _) (ha.bound _)).trans_eq (two_mul _).symm)

private theorem shift_zero (ha : PD a) (r : ℤ) :
    Tendsto (fun K => av a r K - av a 0 K) atTop (𝓝 0) := by
  induction r using Int.induction_on with
  | zero => simp
  | succ i ih =>
    simpa only [sub_add_sub_cancel, zero_add] using (step_shift ha i).add ih
  | pred i ih =>
    have h' := ih.sub (step_shift ha (-(i:ℤ)-1))
    simpa only [sub_add_cancel,sub_sub_sub_cancel_left,sub_zero] using h'

private theorem corr_shift (ha : PD a) {n : ℕ} (t : Fin n → ℤ) (c : Fin n → ℝ)
    (hc : ∑ i, c i = 1) :
    Tendsto (fun K => av (corr a t c) 0 K - av a 0 K) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (f := fun i K => c i * (av a (-t i) K - av a 0 K))
    (a := fun i => c i * 0) univ (fun i _ => tendsto_const_nhds.mul (shift_zero ha _))
  simp only [mul_zero,sum_const_zero] at h
  apply h.congr
  intro K
  simp only [mul_sub, sum_sub_distrib,← sum_mul,hc,one_mul]
  congr 1
  unfold av corr
  simp only [add_zero, sub_eq_add_neg, ← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm]

/-- The one-sided Cesàro means of a real positive-definite sequence
converge to the nonnegative infimum of the affine energies. -/
theorem pd_mean {a : ℤ → ℝ} (ha : PD a) :
    ∃ b : ℝ, 0 ≤ b ∧ Tendsto (fun K : ℕ => (∑ h ∈ Finset.Ioc 0 K, a h) / K) atTop (𝓝 b) := by
  let b := sInf (levels a)
  refine ⟨b,le_csInf (lev_ne a) (lev_pos ha),Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  obtain ⟨n,t,c,hc,hclose⟩ := near_constant ha (half_pos he)
  have h := Metric.tendsto_nhds.mp (corr_shift ha t c hc) _ (half_pos he)
  filter_upwards [h,eventually_gt_atTop 0] with K hK hpos
  rw [Real.dist_eq,sub_zero] at hK
  have hk : 0 < (K : ℝ) := by positivity
  have hmean : |av (corr a t c) 0 K - b| ≤ ε/2 := by
    unfold av
    rw [div_sub' hk.ne',abs_div,abs_of_pos hk]
    apply (div_le_iff₀ hk).mpr
    have eq : (∑ _i ∈ Ioc 0 K, b) = (K:ℝ) * b := by simp
    rw [← eq,← sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ Ioc 0 K, |corr a t c ((i:ℤ) + 0) - b| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Ioc 0 K, ε/2 := sum_le_sum fun i _ => (hclose _).le
      _ = _ := by simp [mul_comm]
  have hgoal : |av a 0 K - b| < ε := by
    rw [abs_lt] at hK ⊢
    rw [abs_le] at hmean
    constructor <;> linarith
  simpa [Real.dist_eq,av] using hgoal

end Weighted.HostKra

/-! ## PDBase -/

namespace Weighted.HostKra

open Filter MeasureTheory Finset
open scoped InnerProductSpace

private theorem pd_gram {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a : ℤ → ℝ) (v : ℤ → V) (h : ∀ i j : ℤ, a (j-i) = ⟪v i, v j⟫_ℝ) : PD a := by
  constructor
  · intro n
    simpa only [zero_sub, sub_zero] using
      (h n 0).trans ((real_inner_comm _ _).trans (h 0 n).symm)
  · intro n t c
    have hp := sq_nonneg ‖∑ i, c i • v (t i)‖
    rw [← real_inner_self_eq_norm_sq, sum_inner] at hp
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, ← mul_assoc] at hp
    simpa only [h, mul_comm, mul_assoc, mul_left_comm] using hp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private theorem correlation_inner (T : Action μ) (f : Obs X) (i j : ℤ) :
    (∫ x, (diff T (j-i) f) x ∂μ) =
      ⟪vec μ (shift T i f), vec μ (shift T j f)⟫_ℝ := by
  rw [vec_inner, ← (T.preserve i).integral_comp']
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change f (T.op i x) * f (T.op (j-i) (T.op i x)) = f (T.op i x) * f (T.op j x)
  rw [← T.add, sub_add_cancel]

/-- A correlation sequence is the Gram kernel of the translated observable. -/
theorem pd_base (T : Action μ) (f : Obs X) :
    PD (fun h => ∫ x, (diff T h f) x ∂μ) :=
  pd_gram _ (fun i => vec μ (shift T i f)) (correlation_inner T f)

/-- Subtracting the squared mean corresponds to removing the constant
component of each translate in L². -/
theorem pd_center (T : Action μ) (f : Obs X) :
    PD (fun h => (∫ x, (diff T h f) x ∂μ) - (∫ x, f x ∂μ)^2) := by
  let one : Obs X := ⟨fun _ => 1, measurable_const, fun _ => by simp⟩
  let m := ∫ x, f x ∂μ
  let v (i : ℤ) := vec μ (shift T i f)
  let u := vec μ one
  have hu : ⟪u, u⟫_ℝ = 1 := by
    rw [show u = vec μ one from rfl, vec_inner]
    simp [one]
  have hm (i : ℤ) : ⟪v i, u⟫_ℝ = m := by
    unfold v u
    rw [vec_inner]
    simpa [one, shift, m] using (T.preserve i).integral_comp' f.val
  have hm' (i : ℤ) : ⟪u, v i⟫_ℝ = m := (real_inner_comm _ _).trans (hm i)
  refine pd_gram _ (fun i => v i - m • u) ?_
  intro i j
  change (∫ x, (diff T (j-i) f) x ∂μ) - m^2 = ⟪v i - m • u, v j - m • u⟫_ℝ
  rw [correlation_inner, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, hu, hm, hm']
  change ⟪v i, v j⟫_ℝ - m^2 = _
  ring

end Weighted.HostKra

/-! ## Powers -/

namespace Weighted.HostKra
open Filter MeasureTheory Finset
open scoped Topology
noncomputable section

/-- A pointwise limit of Cesàro averages of positive definite kernels
is positive definite. Each quadratic form is a finite sum. -/
private theorem pd_mean_limit {u : ℕ → ℤ → ℝ} {g : ℤ → ℝ}
    (hu : ∀ h, PD (u h))
    (hg : ∀ t, Tendsto (fun K : ℕ => (∑ h ∈ Ioc 0 K, u h t) / K)
      atTop (𝓝 (g t))) : PD g := by
  constructor
  · intro t
    apply tendsto_nhds_unique (hg (-t))
    apply (hg t).congr'
    filter_upwards with K
    exact congrArg (· / (K:ℝ)) (sum_congr rfl fun h _ => ((hu h).1 t).symm)
  intro n t c
  let m (K : ℕ) (a : ℤ) := (∑ h ∈ Ioc 0 K, u h a) / (K:ℝ)
  have ht : Tendsto (fun K => ∑ i, ∑ j, c i * c j * m K (t j - t i)) atTop
      (𝓝 (∑ i, ∑ j, c i * c j * g (t j - t i))) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact (hg _).const_mul _
  apply ge_of_tendsto' ht
  intro K
  unfold m
  simp only [← mul_div_assoc, mul_sum, ← sum_div]
  apply div_nonneg _ (Nat.cast_nonneg _)
  have h := sum_nonneg (s := Ioc 0 K) (fun h _ => (hu h).2 n t c)
  rw [sum_comm] at h
  apply h.trans_eq
  exact sum_congr rfl fun i _ => sum_comm

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} (T : Action μ)

/-- The order j Host–Kra quantity raised to 2^j, with the integral as
the order-zero starting value. Convergence of each defining mean is
proved in `power_rec`. -/
def power : ℕ → Obs X → ℝ
  | 0, f => ∫ x, f x ∂μ
  | n+1, f => limUnder atTop
      (fun K : ℕ => (∑ h ∈ Ioc 0 K, power n (diff T h f)) / K)

theorem power_zero (f : Obs X) : power T 0 f = ∫ x, f x ∂μ := rfl

private theorem power_diff_commute (s h : ℤ) (f : Obs X) :
    diff T s (diff T h f) = diff T h (diff T s f) := by
  have hv : (diff T s (diff T h f)).val = (diff T h (diff T s f)).val := by
    funext x
    change (f x * f (T.op h x)) * (f (T.op s x) * f (T.op h (T.op s x))) =
      (f x * f (T.op s x)) * (f (T.op h x) * f (T.op s (T.op h x)))
    rw [← T.add,← T.add,add_comm h s]
    ring
  exact (Obs.mk.injEq ..).mpr hv

private theorem power_diff_shift (n h : ℤ) (f : Obs X) :
    diff T h (shift T n f) = shift T n (diff T h f) := by
  have hv : (diff T h (shift T n f)).val = (shift T n (diff T h f)).val := by
    funext x
    change f (T.op n x) * f (T.op n (T.op h x)) =
      f (T.op n x) * f (T.op h (T.op n x))
    rw [← T.add,← T.add,add_comm h n]
  exact (Obs.mk.injEq ..).mpr hv

theorem power_invariant (j : ℕ) (n : ℤ) (f : Obs X) :
    power T j (shift T n f) = power T j f := by
  induction j generalizing f with
  | zero => exact (T.preserve n).integral_comp' f.val
  | succ j ih =>
    rw [power,power]
    simp_rw [power_diff_shift,ih]

variable [IsProbabilityMeasure μ]

/-- At every order and for every observable, the lag sequence is
positive definite. The induction commutes the two multiplicative
differences before averaging over the inner lag. -/
theorem power_pd (j : ℕ) (f : Obs X) :
    PD (fun h => power T j (diff T h f)) := by
  induction j generalizing f with
  | zero => exact pd_base T f
  | succ j ih =>
    apply pd_mean_limit (u := fun k h => power T j (diff T h (diff T k f)))
      (fun k => ih (diff T k f))
    intro t
    obtain ⟨b,_,hb⟩ := pd_mean (ih (diff T t f))
    rw [power,hb.limUnder_eq]
    apply hb.congr'
    filter_upwards with K
    apply congrArg (· / (K:ℝ))
    exact sum_congr rfl fun k _ => congrArg (power T j) (power_diff_commute T k t f)

theorem power_rec (j : ℕ) (f : Obs X) :
    Tendsto (fun K : ℕ => (∑ h ∈ Ioc 0 K, power T j (diff T h f)) / (K:ℝ))
      atTop (𝓝 (power T (j+1) f)) := by
  obtain ⟨b,_,hb⟩ := pd_mean (power_pd T j f)
  rw [power,hb.limUnder_eq]
  exact hb

theorem power_nonneg (j : ℕ) (f : Obs X) : 0 ≤ power T (j+1) f := by
  obtain ⟨b,hb,ht⟩ := pd_mean (power_pd T j f)
  rw [power,ht.limUnder_eq]
  exact hb

end
end Weighted.HostKra

/-! ## Seminorm -/

namespace Weighted.HostKra

open Filter Finset MeasureTheory
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (T : Action μ)

/-- The order-j Host–Kra quantity. At order zero use the absolute
integral, since nonnegativity in Laws also includes the unused index 0. -/
noncomputable def seminorm (j : ℕ) (f : Obs X) : ℝ :=
  |power T j f| ^ (1 / 2^j : ℝ)

theorem seminorm_eq (j : ℕ) (hj : 0 < j) (f : Obs X) :
    seminorm T j f = (power T j f) ^ (1 / 2^j : ℝ) := by
  cases j with
  | zero => omega
  | succ j => rw [seminorm, abs_of_nonneg (power_nonneg T j f)]

theorem seminorm_pow (j : ℕ) (hj : 0 < j) (f : Obs X) :
    (seminorm T j f) ^ (2^j) = power T j f := by
  have hnn : 0 ≤ power T j f := by
    cases j with
    | zero => omega
    | succ j => exact power_nonneg T j f
  rw [seminorm_eq T j hj f, one_div]
  simpa using Real.rpow_inv_natCast_pow hnn (by positivity : (2:ℕ)^j ≠ 0)

/-- The mean of the centered correlation is nonnegative, which gives
the order-one bound without any ergodicity assumption. -/
theorem power_one_ge (f : Obs X) : (∫ x, f x ∂μ)^2 ≤ power T 1 f := by
  obtain ⟨b, hb, hlim⟩ := pd_mean (pd_center T f)
  have h : power T 1 f - (∫ x, f x ∂μ)^2 = b := by
    apply tendsto_nhds_unique _ hlim
    apply ((power_rec T 0 f).sub_const ((∫ x, f x ∂μ)^2)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with K hK
    simp only [power_zero, sum_sub_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero,
      nsmul_eq_mul]
    field_simp
  exact sub_nonneg.mp (h ▸ hb)

theorem seminorm_laws : Laws T (seminorm T) where
  nonneg j f := Real.rpow_nonneg (abs_nonneg _) _
  base f := by
    have hnn : 0 ≤ seminorm T 1 f := Real.rpow_nonneg (abs_nonneg _) _
    apply le_of_sq_le_sq _ hnn
    rw [sq_abs, show (seminorm T 1 f)^2 = power T 1 f by
      simpa using seminorm_pow T 1 one_pos f]
    exact power_one_ge T f
  invariant j n f := by rw [seminorm, power_invariant, seminorm]
  recursion j hj f := by
    simp only [seminorm_pow T j hj, seminorm_pow T (j+1) (Nat.succ_pos _)]
    exact power_rec T j f

/-- Weighted interval estimate with the recursively constructed
quantities and an explicit constant depending only on the speeds. -/
theorem weighted_seminorm {ι : Type*} (l r : ℕ → ℤ)
    (hlen : Tendsto (fun N => (Ico (l N) (r N)).card) atTop atTop)
    (S : Finset ι) (hne : S.Nonempty) (c : ι → ℤ)
    (hc : ∀ j ∈ S, c j ≠ 0) (hdis : Set.InjOn c S)
    (g : ι → Obs X) (b : ℤ → ℝ) (hb : ∀ n, |b n| ≤ 1) :
    limsup (fun N => ‖mean T l r S c g b N‖) atTop ≤
      4 * ((S.sup (fun j => (c j).natAbs) : ℕ) : ℝ) *
        S.inf' hne (fun i => seminorm T (S.card+1) (g i)) :=
  weighted_bound T l r hlen (seminorm_laws T) S hne c hc hdis g b hb

end Weighted.HostKra

/-! ## Monotonicity -/

namespace Weighted.HostKra
open Filter MeasureTheory Finset
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (T : Action μ)

theorem power_abs_le_one (j : ℕ) (f : Obs X) : |power T j f| ≤ 1 := by
  induction j generalizing f with
  | zero =>
    rw [power_zero,← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := f.val) (C := (1:ℝ))
      (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact f.bound _))
  | succ j ih =>
    rw [abs_of_nonneg (power_nonneg T j f)]
    apply le_of_tendsto' (power_rec T j f)
    intro K
    apply div_le_one_of_le₀ _ (by positivity)
    have ht (h : ℕ) : power T j (diff T h f) ≤ 1 := (le_abs_self _).trans (ih _)
    simpa [Nat.card_Ioc] using sum_le_sum (s := Ioc 0 K) (fun h _ => ht h)

/-- Jensen applied to one more lag gives monotonicity after the
appropriate change of exponents. At order zero the integral need
not itself be nonnegative. -/
theorem power_succ_ge_sq (j : ℕ) (f : Obs X) :
    (power T j f)^2 ≤ power T (j+1) f := by
  induction j generalizing f with
  | zero => exact power_one_ge T f
  | succ j ih =>
    apply le_of_tendsto_of_tendsto ((power_rec T j f).pow 2) (power_rec T (j+1) f)
    filter_upwards [eventually_gt_atTop 0] with K hk
    let g (h : ℕ) := power T j (diff T h f)
    have hav : (∑ h ∈ Ioc 0 K, g h)^2 ≤ (K:ℝ) * ∑ h ∈ Ioc 0 K, (g h)^2 := by
      simpa [Nat.card_Ioc] using sum_mul_sq_le_sq_mul_sq (Ioc 0 K) (fun _ => (1:ℝ)) g
    change ((∑ h ∈ Ioc 0 K, g h) / (K:ℝ))^2 ≤ _
    calc
      _ ≤ (∑ h ∈ Ioc 0 K, (g h)^2) / (K:ℝ) := by
        rw [div_pow]
        field_simp
        exact hav
      _ ≤ _ := div_le_div_of_nonneg_right (sum_le_sum (fun _ _ => ih _)) (Nat.cast_nonneg _)

/-- The normalized seminorms are nondecreasing in the order. -/
theorem seminorm_monotone (f : Obs X) : Monotone (fun j => seminorm T j f) := by
  apply monotone_nat_of_le_succ
  intro j
  have hu := seminorm_laws T
  have hpow (k : ℕ) : (seminorm T k f)^(2^k) = |power T k f| := by
    cases k with
    | zero => simp [seminorm]
    | succ k =>
      rw [seminorm_pow T _ (by omega) f,abs_of_nonneg (power_nonneg T k f)]
  apply (pow_le_pow_iff_left₀ (hu.nonneg j f) (hu.nonneg (j+1) f)
    (show 2^(j+1) ≠ (0:ℕ) by positivity)).mp
  rw [seminorm_pow T (j+1) (by omega) f,pow_succ, pow_mul,hpow, sq_abs]
  exact power_succ_ge_sq T j f

/-- A null seminorm at a higher order can be used for a shorter
list of distinct speeds. -/
theorem seminorm_null_of_le {i j : ℕ} (hij : i ≤ j) (f : Obs X)
    (hz : seminorm T j f = 0) : seminorm T i f = 0 :=
  le_antisymm (((seminorm_monotone T f) hij).trans_eq hz) ((seminorm_laws T).nonneg _ _)

end Weighted.HostKra

/-! ## Replacing factors in weighted interval averages -/

namespace Weighted.HostKra

open Filter Finset MeasureTheory
open scoped Topology
noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {ι : Type*}


/-- The factor 1/2 keeps the difference inside the unit ball. -/
def halfDiff (f g : Obs X) : Obs X :=
  ⟨fun x => (f x - g x) / 2, (f.meas.sub g.meas).div_const _, fun x => by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      ((abs_sub _ _).trans (by linarith [f.bound x, g.bound x]))⟩

variable (T : Action μ)

/-- The average over the natural interval (l N, r N], including arbitrary
bounded real weights. The speeds may have either sign. -/
def natMean (l r : ℕ → ℕ) (S : Finset ι) (c : ι → ℤ) (g : ι → Obs X)
    (b : ℕ → ℝ) (N : ℕ) : Lp ℝ 2 μ :=
  (((Ioc (l N) (r N)).card : ℝ)⁻¹) •
    ∑ n ∈ Ioc (l N) (r N), b n • vec μ (row T S c g n)

theorem natMean_eq_mean (l r : ℕ → ℕ) (S : Finset ι) (c : ι → ℤ) (g : ι → Obs X)
    (b : ℕ → ℝ) :
    natMean T l r S c g b =
      mean T (fun N => (l N:ℤ)+1) (fun N => (r N:ℤ)+1) S c g (fun n => b n.toNat) := by
  funext N
  unfold natMean mean
  dsimp only
  rw [Nat.card_Ioc, Int.card_Ico, show ((r N:ℤ)+1-((l N:ℤ)+1)).toNat = r N-l N by omega]
  congr 1
  refine sum_bij (fun n _ => (n:ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    rw [mem_Ioc] at hn
    rw [mem_Ico]
    omega
  · intros
    omega
  · intro n hn
    rw [mem_Ico] at hn
    refine ⟨n.toNat, mem_Ioc.mpr ?_, ?_⟩ <;> omega
  · intro n _
    simp [terms]

theorem weighted_null_Ioc (l r : ℕ → ℕ)
    (hlen : Tendsto (fun N => r N - l N) atTop atTop)
    (S : Finset ι) (c : ι → ℤ) (hc : ∀ j ∈ S, c j ≠ 0) (hdis : Set.InjOn c S)
    (g : ι → Obs X) (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ 1)
    (i : ι) (hi : i ∈ S) (hz : seminorm T (S.card+1) (g i) = 0) :
    Tendsto (natMean T l r S c g b) atTop (𝓝 0) := by
  rw [natMean_eq_mean]
  refine weighted_null T _ _ ?_ (seminorm_laws T) S c hc hdis g _
    (fun n => hb n.toNat) i hi hz
  simpa only [Int.card_Ico, add_sub_add_right_eq_sub, Int.toNat_sub] using hlen

private theorem vec_eq_ae (g : Obs X) : (vec μ g : X → ℝ) =ᵐ[μ] g.val :=
  MemLp.coeFn_toLp _

private theorem row_change (S : Finset ι) (c : ι → ℤ) (g h k : ι → Obs X)
    (i : ι) (hi : i ∈ S) (hk : k i = halfDiff (g i) (h i))
    (he : ∀ j ∈ S, j ≠ i → h j = g j ∧ k j = g j) (n : ℤ) :
    vec μ (row T S c g n) - vec μ (row T S c h n) =
      (2:ℝ) • vec μ (row T S c k n) := by
  classical
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (vec μ (row T S c g n)) (vec μ (row T S c h n)),
    Lp.coeFn_smul (2:ℝ) (vec μ (row T S c k n)),
    vec_eq_ae (μ:=μ) (row T S c g n), vec_eq_ae (μ:=μ) (row T S c h n),
    vec_eq_ae (μ:=μ) (row T S c k n)] with x h1 h2 hg hh hk'
  rw [h1,h2,Pi.sub_apply,Pi.smul_apply,hg,hh,hk',smul_eq_mul]
  let p (u : ι → Obs X) := ∏ j ∈ S.erase i, u j (T.op (c j*n) x)
  have split (u : ι → Obs X) :
      row T S c u n x = u i (T.op (c i*n) x) * p u := (mul_prod_erase _ _ hi).symm
  have same (u : ι → Obs X) (hu : ∀ j ∈ S, j ≠ i → u j = g j) : p u = p g := by
    apply prod_congr rfl
    intro j hj
    obtain ⟨hne,hin⟩ := mem_erase.mp hj
    rw [hu j hin hne]
  rw [split,split,split,hk, same h (fun j hj hji => (he j hj hji).1),
    same k (fun j hj hji => (he j hj hji).2)]
  simp only [halfDiff]
  ring

private theorem natMean_change (l r : ℕ → ℕ) (S : Finset ι)
    (c : ι → ℤ) (g h k : ι → Obs X) (b : ℕ → ℝ)
    (i : ι) (hi : i ∈ S) (hk : k i = halfDiff (g i) (h i))
    (he : ∀ j ∈ S, j ≠ i → h j = g j ∧ k j = g j) (N : ℕ) :
    natMean T l r S c g b N - natMean T l r S c h b N =
      (2:ℝ) • natMean T l r S c k b N := by
  unfold natMean
  rw [← smul_sub, smul_comm (2:ℝ), ← sum_sub_distrib, Finset.smul_sum (r := (2:ℝ))]
  congr 1
  apply sum_congr rfl
  intro n _
  rw [← smul_sub, row_change T S c g h k i hi hk he, smul_comm]

private theorem natMean_congr (l r : ℕ → ℕ) (S : Finset ι) (c : ι → ℤ)
    (g h : ι → Obs X) (b : ℕ → ℝ) (he : ∀ i ∈ S, g i = h i) :
    natMean T l r S c g b = natMean T l r S c h b := by
  have hrow (n : ℤ) : row T S c g n = row T S c h n := by
    have heq : (fun x => ∏ i ∈ S, g i (T.op (c i * n) x)) =
        fun x => ∏ i ∈ S, h i (T.op (c i * n) x) := by
      funext x
      exact prod_congr rfl fun i hi => by rw [he i hi]
    unfold row
    congr 1
  unfold natMean
  simp_rw [hrow]

/-- Telescoping the product, one factor at a time. It suffices to impose
the seminorm condition on the coordinates being changed. -/
private theorem replace_on (l r : ℕ → ℕ)
    (hlen : Tendsto (fun N => r N - l N) atTop atTop)
    (S : Finset ι) (c : ι → ℤ) (hc : ∀ j ∈ S, c j ≠ 0) (hdis : Set.InjOn c S)
    (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ 1) (U : Finset ι) (hU : U ⊆ S)
    (g h : ι → Obs X) (he : ∀ j ∈ S, j ∉ U → g j = h j)
    (hz : ∀ i ∈ U, seminorm T (S.card+1) (halfDiff (g i) (h i)) = 0) :
    Tendsto (fun N => natMean T l r S c g b N - natMean T l r S c h b N)
      atTop (𝓝 0) := by
  classical
  induction U using Finset.induction_on generalizing g with
  | empty =>
    rw [natMean_congr T l r S c g h b (fun j hj => he j hj (notMem_empty _))]
    simp
  | @insert i U hi ih =>
    have his : i ∈ S := hU (mem_insert_self ..)
    let p (j : ι) := if j = i then h i else g j
    let k (j : ι) := if j = i then halfDiff (g i) (h i) else g j
    have hk : k i = halfDiff (g i) (p i) := by simp [k,p]
    have hs : ∀ j ∈ S, j ≠ i → p j = g j ∧ k j = g j :=
      fun _ _ hji => by simp [p,k,hji]
    have hsmall := weighted_null_Ioc T l r hlen S c hc hdis k b hb i his
      (by simpa [k] using hz i (mem_insert_self ..))
    have hrest := ih (fun j hj => hU (mem_insert_of_mem hj)) p
      (by
        intro j hj hji
        by_cases eq : j = i
        · simp [p,eq]
        · exact (hs j hj eq).1.trans (he _ hj (by simp [eq,hji])))
      (by
        intro j hj
        have hji : j ≠ i := by rintro rfl; exact hi hj
        simpa [p,hji] using hz j (mem_insert_of_mem hj))
    have split (N : ℕ) : natMean T l r S c g b N - natMean T l r S c h b N =
        (2:ℝ) • natMean T l r S c k b N +
          (natMean T l r S c p b N - natMean T l r S c h b N) := by
      rw [← natMean_change T l r S c g p k b i his hk hs]
      abel
    simp_rw [split]
    simpa only [smul_zero,zero_add] using (hsmall.const_smul (2:ℝ)).add hrest

/-- Replacing each factor by a bounded observable with seminorm-null
difference changes the weighted interval averages by a term tending to
zero in L². The normalisation of the difference keeps it bounded by one. -/
theorem weighted_replace (l r : ℕ → ℕ)
    (hlen : Tendsto (fun N => r N - l N) atTop atTop)
    (S : Finset ι) (c : ι → ℤ) (hc : ∀ j ∈ S, c j ≠ 0) (hdis : Set.InjOn c S)
    (g h : ι → Obs X) (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ 1)
    (hz : ∀ i ∈ S, seminorm T (S.card+1) (halfDiff (g i) (h i)) = 0) :
    Tendsto (fun N => natMean T l r S c g b N - natMean T l r S c h b N)
      atTop (𝓝 0) :=
  replace_on T l r hlen S c hc hdis b hb S (Subset.refl S) g h
    (fun _ hi hni => (hni hi).elim) hz

/-! ## Testing the replacement against a bounded density -/

open scoped InnerProductSpace

/-- Pairing the L² average with an observable expressed as an integral. -/
def testedMean (l r : ℕ → ℕ) (S : Finset ι) (c : ι → ℤ) (g : ι → Obs X)
    (b : ℕ → ℝ) (w : X → ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Ioc (l N) (r N), b n *
    ∫ x, w x * ∏ i ∈ S, g i (T.op (c i * n) x) ∂μ) / (Ioc (l N) (r N)).card

private theorem testedMean_eq_inner (l r : ℕ → ℕ) (S : Finset ι) (c : ι → ℤ)
    (g : ι → Obs X) (b : ℕ → ℝ) (w : X → ℝ) (hw : MemLp w 2 μ) (N : ℕ) :
    testedMean T l r S c g b w N = ⟪hw.toLp w, natMean T l r S c g b N⟫_ℝ := by
  have h (f : Obs X) : ⟪hw.toLp w, vec μ f⟫_ℝ = ∫ x, w x * f x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hw,vec_eq_ae (μ:=μ) f] with x h1 h2
    rw [Real.inner_apply,h1,h2]
  unfold testedMean natMean
  rw [real_inner_smul_right,inner_sum,div_eq_inv_mul]
  simp only [real_inner_smul_right,h]
  rfl

/-- The scalar comparison used with the density of a restricted measure.
Any square-integrable density suffices. -/
theorem weighted_replace_test (l r : ℕ → ℕ)
    (hlen : Tendsto (fun N => r N - l N) atTop atTop)
    (S : Finset ι) (c : ι → ℤ) (hc : ∀ j ∈ S, c j ≠ 0) (hdis : Set.InjOn c S)
    (g h : ι → Obs X) (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ 1)
    (hz : ∀ i ∈ S, seminorm T (S.card+1) (halfDiff (g i) (h i)) = 0)
    (w : X → ℝ) (hw : MemLp w 2 μ) :
    Tendsto (fun N => testedMean T l r S c g b w N - testedMean T l r S c h b w N)
      atTop (𝓝 0) := by
  have ht := weighted_replace T l r hlen S c hc hdis g h b hb hz
  have hcst : Tendsto (fun _ : ℕ => hw.toLp w) atTop (𝓝 (hw.toLp w)) :=
    tendsto_const_nhds
  simp_rw [testedMean_eq_inner T l r S c g b w hw, testedMean_eq_inner T l r S c h b w hw,
    ← inner_sub_right]
  simpa only [inner_zero_right] using hcst.inner ht

end
end Weighted.HostKra

namespace Weighted.HostKra
open Filter Finset MeasureTheory
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (T : Action μ)

private lemma obs_integral (f : Obs X) : Integrable f.val μ :=
  Integrable.of_bound f.meas.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact f.bound x)

private lemma diff_lipschitz (n : ℤ) (f g : Obs X) :
    (∫ x, |diff T n f x - diff T n g x| ∂μ) ≤ 2 * ∫ x, |f x - g x| ∂μ := by
  have hi (u v : Obs X) : Integrable (fun x => |u x - v x|) μ :=
    ((obs_integral u).sub (obs_integral v)).abs
  have he : (∫ x, |shift T n f x - shift T n g x| ∂μ) = ∫ x, |f x - g x| ∂μ :=
    (T.preserve n).integral_comp' (fun x => |f x - g x|)
  calc
    _ ≤ ∫ x, |f x - g x| + |shift T n f x - shift T n g x| ∂μ := by
      refine integral_mono (hi _ _) ((hi f g).add (hi (shift T n f) (shift T n g))) ?_
      intro x
      change |f x * f (T.op n x) - g x * g (T.op n x)| ≤
        |f x - g x| + |f (T.op n x) - g (T.op n x)|
      rw [show f x * f (T.op n x) - g x * g (T.op n x) =
        (f x - g x) * f (T.op n x) + g x * (f (T.op n x) - g (T.op n x)) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (f.bound _))
        (mul_le_of_le_one_left (abs_nonneg _) (g.bound _))
    _ = _ := by rw [integral_add (hi _ _) (hi _ _), he, two_mul]

/-- Each multiplicative difference costs at most twice the original
L¹ error. Iterating this estimate controls all the Host–Kra powers. -/
theorem power_lipschitz (k : ℕ) (f g : Obs X) :
    |power T k f - power T k g| ≤ (2:ℝ)^k * ∫ x, |f x - g x| ∂μ := by
  induction k generalizing f g with
  | zero =>
    rw [power_zero,power_zero,pow_zero,one_mul,← integral_sub (obs_integral f) (obs_integral g)]
    exact abs_integral_le_integral_abs
  | succ k ih =>
    apply le_of_tendsto ((power_rec T k f).sub (power_rec T k g)).abs
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    rw [← sub_div,← sum_sub_distrib,abs_div,show |(N:ℝ)| = N from abs_of_nonneg (Nat.cast_nonneg N),
      div_le_iff₀ (by positivity)]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ Ioc 0 N, (2:ℝ)^k * (2 * ∫ x, |f x - g x| ∂μ) :=
        sum_le_sum fun n _ => (ih (diff T n f) (diff T n g)).trans
          (mul_le_mul_of_nonneg_left (diff_lipschitz T n f g) (by positivity))
      _ = _ := by rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,pow_succ]; ring

/-- Bounded L¹ approximants of an observable with zero seminorm
have seminorms tending to zero at the same order. -/
theorem seminorm_limit {f : Obs X} (g : ℕ → Obs X) (k : ℕ) (hk : 0 < k)
    (hf : seminorm T k f = 0)
    (hg : Tendsto (fun i => ∫ x, |f x - g i x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun i => seminorm T k (g i)) atTop (𝓝 0) := by
  have hz : power T k f = 0 := by
    rw [← seminorm_pow T k hk f, hf, zero_pow (by positivity : (2:ℕ)^k ≠ 0)]
  have h := hg.const_mul ((2:ℝ)^k)
  rw [mul_zero] at h
  have hp : Tendsto (fun i => |power T k (g i)|) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => abs_nonneg _) (fun i => ?_) h
    simpa only [hz,zero_sub,abs_neg] using power_lipschitz T k f (g i)
  have hr := hp.rpow_const (p := (1 / 2^k:ℝ)) (Or.inr (by positivity))
  rw [Real.zero_rpow (by positivity : (1 / 2^k:ℝ) ≠ 0)] at hr
  exact hr

end Weighted.HostKra


/-!
# Weighted averages with a generic scalar sequence

The scalar sequence has the limiting correlations of a bounded
observable on one probability space. The product of translates can
live on a different probability space. At each van der Corput step
one of its factors is removed, and the scalar sequence is replaced by
its lag product. The final estimate depends on the seminorm of the
scalar observable alone.
-/

namespace Weighted.HostKra
open Filter Finset MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {ι : Type*} (T : Action μ) (U : Action ν)

/-- Only the correlations at depth k, for all fixed positive lags,
are needed. In particular, the definition involves no uniformity in
the lag parameters. -/
def CubeGeneric (l r : ℕ → ℤ) : ℕ → Obs X → (ℤ → ℝ) → Prop
  | 0, f, b => Tendsto (fun N => (∑ n ∈ Ico (l N) (r N), b n) /
      ((Ico (l N) (r N)).card : ℝ)) atTop (𝓝 (∫ x, f x ∂μ))
  | k+1, f, b => ∀ h : ℕ, 0 < h →
      CubeGeneric l r k (diff T h f) (dWeight b h)


private lemma anchor_dWeight {b : ℤ → ℝ} (hb : ∀ n, |b n| ≤ 1) (h : ℕ) :
    ∀ n, |dWeight b h n| ≤ 1 := by
  intro n
  rw [dWeight,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hb _)).trans (hb _)

private lemma anchor_lag [DecidableEq ι] (S : Finset ι) (c : ι → ℤ)
    (g : ι → Obs Z) (b : ℤ → ℝ) (h : ℕ) (J : Finset ℤ) {j : ι} (hj : j ∈ S) :
    |∑ n ∈ J, ⟪terms U S c g b (n+h), terms U S c g b n⟫_ℝ| ≤
      ‖∑ n ∈ J, terms U (S.erase j) (fun i => c i - c j) (dObs U c g h) (dWeight b h) n‖ := by
  simp_rw [fun n => lag U S c g b h n hj]
  rw [← sum_inner]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (vec_bound _))

private lemma empty_terms (J : Finset ℤ) (c : ι → ℤ) (g : ι → Obs Z) (b : ℤ → ℝ) :
    ‖∑ n ∈ J, terms U ∅ c g b n‖ / (J.card:ℝ) ≤ |(∑ n ∈ J, b n) / (J.card:ℝ)| := by
  have eq (n : ℤ) : row U ∅ c g n = row U ∅ c g 0 := by
    simp [row]
  unfold terms
  simp_rw [eq]
  rw [← Finset.sum_smul,norm_smul,Real.norm_eq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) J.card)]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (abs_nonneg _) (vec_bound _)) (Nat.cast_nonneg _)

/-- A weight-side bound, uniform in all the speeds on the second system. -/
theorem anchor_estimate (l r : ℕ → ℤ)
    (hlen : Tendsto (fun N => (Ico (l N) (r N)).card) atTop atTop)
    (S : Finset ι) (c : ι → ℤ) (f : Obs X) (g : ι → Obs Z)
    (b : ℤ → ℝ) (hb : ∀ n, |b n| ≤ 1) (hgen : CubeGeneric T l r S.card f b)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ‖∑ n ∈ Ico (l N) (r N), terms U S c g b n‖ /
      ((Ico (l N) (r N)).card : ℝ) ≤ 2 * seminorm T (S.card + 1) f + ε := by
  classical
  induction S using Finset.strongInductionOn generalizing c f g b ε with
  | _ S ih =>
    have hlaw := seminorm_laws T
    rcases S.eq_empty_or_nonempty with hS | ⟨j,hj⟩
    · subst S
      rw [card_empty,CubeGeneric] at hgen
      have ht := hgen.abs.eventually_lt_const (lt_add_of_pos_right _ hε)
      filter_upwards [ht] with N hN
      rw [card_empty,zero_add]
      exact (empty_terms U _ c g b).trans
        (hN.le.trans (by linarith [hlaw.base f,hlaw.nonneg 1 f]))
    have hs : 0 < S.card := card_pos.mpr ⟨j,hj⟩
    have hv (n : ℤ) : ‖terms U S c g b n‖ ≤ 1 := by
      rw [terms,norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb n)).trans (vec_bound _)
    have hl (h : ℕ) (hh : 0 < h) (δ : ℝ) (hδ : 0 < δ) :
        ∀ᶠ N in atTop,
          |∑ n ∈ Ico (l N) (r N), ⟪terms U S c g b (n+h), terms U S c g b n⟫_ℝ| /
            ((Ico (l N) (r N)).card : ℝ) ≤
              2 * seminorm T S.card (diff T h f) + δ := by
      have he : S.card = (S.erase j).card + 1 := (card_erase_add_one hj).symm
      have hgen' := hgen
      rw [he,CubeGeneric] at hgen'
      have hu := ih (S.erase j) (erase_ssubset hj) (fun i => c i - c j)
        (diff T h f) (dObs U c g h) (dWeight b h) (anchor_dWeight hb h) (hgen' h hh) δ hδ
      rw [← he] at hu
      filter_upwards [hu] with N hN
      exact (div_le_div_of_nonneg_right (anchor_lag U S c g b h _ hj) (Nat.cast_nonneg _)).trans hN
    have hlam (δ : ℝ) (hδ : 0 < δ) :
        ∀ᶠ K : ℕ in atTop,
          (∑ h ∈ Ioc 0 K, 2 * seminorm T S.card (diff T h f)) / K ≤
            2 * (seminorm T (S.card + 1) f)^2 + δ := by
      simpa using lag_mean T hlaw S.card hs f 1 one_ne_zero 2 (by norm_num) δ hδ
    have hvdc := van_der_corput (terms U S c g b) hv l r hlen
      (fun h => 2 * seminorm T S.card (diff T h f)) hl
      (2 * (seminorm T (S.card + 1) f)^2) (by positivity) hlam ε hε
    rw [show 2 * (2 * (seminorm T (S.card+1) f)^2) =
        (2 * seminorm T (S.card+1) f)^2 by ring,
      Real.sqrt_sq (mul_nonneg (by norm_num) (hlaw.nonneg _ _))] at hvdc
    exact hvdc

theorem anchor_bound (l r : ℕ → ℤ)
    (hlen : Tendsto (fun N => (Ico (l N) (r N)).card) atTop atTop)
    (S : Finset ι) (c : ι → ℤ) (f : Obs X) (g : ι → Obs Z)
    (b : ℤ → ℝ) (hb : ∀ n, |b n| ≤ 1) (hgen : CubeGeneric T l r S.card f b) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
      ‖mean U l r S c g b N‖ ≤ 2 * seminorm T (S.card+1) f + ε := by
  intro ε hε
  simpa only [mean_norm] using anchor_estimate T U l r hlen S c f g b hb hgen ε hε

theorem anchor_null (l r : ℕ → ℤ)
    (hlen : Tendsto (fun N => (Ico (l N) (r N)).card) atTop atTop)
    (S : Finset ι) (c : ι → ℤ) (f : Obs X) (g : ι → Obs Z)
    (b : ℤ → ℝ) (hb : ∀ n, |b n| ≤ 1) (hgen : CubeGeneric T l r S.card f b)
    (hz : seminorm T (S.card+1) f = 0) :
    Tendsto (mean U l r S c g b) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [anchor_bound T U l r hlen S c f g b hb hgen _ (half_pos hε)] with N hN
  rw [dist_zero_right]
  rw [hz,mul_zero,zero_add] at hN
  exact hN.trans_lt (half_lt_self hε)

theorem anchor_bound_Ioc (l r : ℕ → ℕ)
    (hlen : Tendsto (fun N => r N - l N) atTop atTop)
    (S : Finset ι) (c : ι → ℤ) (f : Obs X) (g : ι → Obs Z)
    (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ 1)
    (hgen : CubeGeneric T (fun N => (l N:ℤ)+1) (fun N => (r N:ℤ)+1)
      S.card f (fun n => b n.toNat)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
      ‖natMean U l r S c g b N‖ ≤ 4 * seminorm T (S.card+1) f + ε := by
  intro ε hε
  have hlen' : Tendsto (fun N => (Ico ((l N:ℤ)+1) ((r N:ℤ)+1)).card) atTop atTop := by
    simpa only [Int.card_Ico, add_sub_add_right_eq_sub, Int.toNat_sub] using hlen
  filter_upwards [anchor_bound T U _ _ hlen' S c f g _ (fun n => hb n.toNat) hgen ε hε]
    with N hN
  rw [natMean_eq_mean]
  exact hN.trans (by linarith [(seminorm_laws T).nonneg (S.card+1) f])

theorem anchor_null_Ioc (l r : ℕ → ℕ)
    (hlen : Tendsto (fun N => r N - l N) atTop atTop)
    (S : Finset ι) (c : ι → ℤ) (f : Obs X) (g : ι → Obs Z)
    (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ 1)
    (hgen : CubeGeneric T (fun N => (l N:ℤ)+1) (fun N => (r N:ℤ)+1)
      S.card f (fun n => b n.toNat)) (hz : seminorm T (S.card+1) f = 0) :
    Tendsto (natMean U l r S c g b) atTop (𝓝 0) := by
  rw [natMean_eq_mean]
  refine anchor_null T U _ _ ?_ S c f g _ (fun n => hb n.toNat) hgen hz
  simpa only [Int.card_Ico, add_sub_add_right_eq_sub, Int.toNat_sub] using hlen

end
end Weighted.HostKra

namespace Weighted.HostKra
open Filter Finset MeasureTheory Topology

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {μ : Measure X}

/-- Genericity on continuous functions passes to all finite products of
positive translates. The values assigned at negative times are immaterial. -/
theorem cube_generic_of_continuous (T : Action μ) (ht : ∀ n : ℕ, Continuous (T.op n))
    (l r : ℕ → ℕ) (x : X)
    (hgen : ∀ f : X → ℝ, Continuous f →
      Tendsto (fun N => (∑ n ∈ Ioc (l N) (r N), f (T.op n x)) /
        ((Ioc (l N) (r N)).card : ℝ)) atTop (𝓝 (∫ y, f y ∂μ)))
    (k : ℕ) (f : Obs X) (hf : Continuous f.val) :
    CubeGeneric T (fun N => (l N:ℤ)+1) (fun N => (r N:ℤ)+1) k f
      (fun n : ℤ => f (T.op (n.toNat:ℤ) x)) := by
  have aux (j : ℕ) (g : Obs X) (hg : Continuous g.val) (b : ℤ → ℝ)
      (hb : ∀ n : ℕ, b n = g (T.op n x)) :
      CubeGeneric T (fun N => (l N:ℤ)+1) (fun N => (r N:ℤ)+1) j g b := by
    induction j generalizing g b with
    | zero =>
      rw [CubeGeneric]
      refine (hgen _ hg).congr' (.of_forall fun N => ?_)
      dsimp only
      rw [Nat.card_Ioc, Int.card_Ico,
        show ((r N:ℤ)+1-((l N:ℤ)+1)).toNat = r N-l N by omega]
      congr 1
      refine sum_bij (fun n _ => (n:ℤ)) ?_ ?_ ?_ ?_
      · intro n hn
        rw [mem_Ioc] at hn
        rw [mem_Ico]
        omega
      · intros
        omega
      · intro n hn
        rw [mem_Ico] at hn
        refine ⟨n.toNat,mem_Ioc.mpr ?_,?_⟩ <;> omega
      · exact fun n _ => (hb n).symm
    | succ j ih =>
      rw [CubeGeneric]
      intro h _
      refine ih _ (hg.mul (hg.comp (ht h))) _ ?_
      intro n
      rw [dWeight,← Nat.cast_add,hb,hb,Nat.cast_add,add_comm (n:ℤ),T.add,mul_comm]
      rfl
  exact aux k f hf _ fun n => by simp

end Weighted.HostKra


/-!
# Approximation of the two return averages by continuous functions

Each change of a bounded factor costs its own L¹ error, evaluated
against the relevant marginal. The pointwise orbit value in the first
average is kept fixed.
-/

namespace BLMS.Approx
open Filter Finset MeasureTheory Topology
open scoped Classical ENNReal
noncomputable section

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- A measurable function with values in the unit interval. -/
structure UnitFun (f : X → ℝ) : Prop where
  meas : Measurable f
  bound : ∀ x, f x ∈ Set.Icc (0:ℝ) 1

def error (μ : Measure X) (f g : X → ℝ) := ∫ x, |f x - g x| ∂μ

variable {μ : Measure X} [IsFiniteMeasure μ] {f g : X → ℝ}

lemma UnitFun.abs_le (hf : UnitFun f) (x : X) : |f x| ≤ 1 :=
  (abs_of_nonneg (hf.bound x).1).trans_le (hf.bound x).2

lemma UnitFun.integrable (hf : UnitFun f) : Integrable f μ :=
  Integrable.of_bound hf.meas.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hf.abs_le x)

lemma UnitFun.mul (hf : UnitFun f) (hg : UnitFun g) : UnitFun (fun x => f x * g x) :=
  ⟨hf.meas.mul hg.meas,fun x => ⟨mul_nonneg (hf.bound x).1 (hg.bound x).1,
    (mul_le_of_le_one_left (hg.bound x).1 (hf.bound x).2).trans (hg.bound x).2⟩⟩

lemma UnitFun.comp {q : Z → X} (hf : UnitFun f) (hq : Measurable q) :
    UnitFun (fun z => f (q z)) := ⟨hf.meas.comp hq, fun z => hf.bound (q z)⟩

lemma UnitFun.prod {ι : Type*} (s : Finset ι) {u : ι → X → ℝ}
    (hu : ∀ i, UnitFun (u i)) : UnitFun (fun x => ∏ i ∈ s, u i x) :=
  ⟨s.measurable_prod (fun i _ => (hu i).meas),fun x =>
    ⟨prod_nonneg (fun i _ => ((hu i).bound x).1),
      prod_le_one₀ (fun i _ => ((hu i).bound x).1) (fun i _ => ((hu i).bound x).2)⟩⟩

lemma error_nonneg (ν : Measure X) (u v : X → ℝ) : 0 ≤ error ν u v :=
  integral_nonneg (fun _ => abs_nonneg _)

/-- Continuous approximants may be truncated to [0,1] without increasing
the L¹ distance. -/
theorem continuous_approx [TopologicalSpace X] [BorelSpace X] [R1Space X]
    [WeaklyLocallyCompactSpace X] [μ.Regular] (hf : UnitFun f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → ℝ, Continuous g ∧ UnitFun g ∧ error μ f g ≤ ε := by
  obtain ⟨u,_,hu,hc,hi⟩ :=
    (hf.integrable (μ:=μ)).exists_hasCompactSupport_integral_sub_le hε
  let g (x : X) := min 1 (max 0 (u x))
  have hgc : Continuous g := continuous_const.min (continuous_const.max hc)
  have hgb : UnitFun g := ⟨hgc.measurable, fun x =>
    ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩⟩
  refine ⟨g,hgc,hgb,le_trans ?_ hu⟩
  apply integral_mono (hf.integrable.sub hgb.integrable).abs (hf.integrable.sub hi).norm
  intro x
  change |f x - g x| ≤ ‖f x - u x‖
  rw [Real.norm_eq_abs]
  obtain ⟨h1,h2⟩ := hf.bound x
  unfold g
  by_cases h : 0 ≤ u x
  · rw [max_eq_right h]
    by_cases h' : u x ≤ 1
    · rw [min_eq_right h']
    · rw [min_eq_left (by linarith),abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
      linarith
  · rw [max_eq_left (by linarith),min_eq_right zero_le_one,sub_zero,
      abs_of_nonneg h1,abs_of_nonneg (by linarith)]
    linarith

private lemma mul_error {x y z w : ℝ} (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |x*y-z*w| ≤ |x-z| + |y-w| := by
  rw [show x*y-z*w = (x-z)*y + z*(y-w) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hy)
    (mul_le_of_le_one_left (abs_nonneg _) hz)

theorem prod_error {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i, |u i| ≤ 1) (hv : ∀ i, |v i| ≤ 1) :
    |(∏ i ∈ s, u i) - ∏ i ∈ s, v i| ≤ ∑ i ∈ s, |u i-v i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h : |∏ j ∈ s, u j| ≤ 1 := by
      rw [abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => hu j)
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    exact (mul_error h (hv i)).trans (add_le_add le_rfl ih)

/-- No independence assumption on the factors is required. -/
theorem integral_error {ι : Type*} (s : Finset ι)
    {G G' H H' : X → ℝ} {u v : ι → X → ℝ}
    (hG : UnitFun G) (hG' : UnitFun G') (hH : UnitFun H) (hH' : UnitFun H')
    (hu : ∀ i, UnitFun (u i)) (hv : ∀ i, UnitFun (v i)) :
    |(∫ x, G x * H x * ∏ i ∈ s, u i x ∂μ) -
      ∫ x, G' x * H' x * ∏ i ∈ s, v i x ∂μ| ≤
        error μ G G' + error μ H H' + ∑ i ∈ s, error μ (u i) (v i) := by
  have hi : Integrable (fun x => |G x-G' x|) μ :=
    (hG.integrable.sub hG'.integrable).abs
  have hj : Integrable (fun x => |H x-H' x|) μ :=
    (hH.integrable.sub hH'.integrable).abs
  have hk (i : ι) (_ : i ∈ s) : Integrable (fun x => |u i x-v i x|) μ :=
    ((hu i).integrable.sub (hv i).integrable).abs
  have left := ((hG.mul hH).mul (UnitFun.prod s hu)).integrable (μ:=μ)
  have right := ((hG'.mul hH').mul (UnitFun.prod s hv)).integrable (μ:=μ)
  have hij : Integrable (fun x => |G x-G' x| + |H x-H' x|) μ := hi.add hj
  unfold error
  rw [← integral_sub left right,← Real.norm_eq_abs,← integral_finsetSum s hk,
    ← integral_add hi hj,← integral_add hij (integrable_finsetSum s hk)]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (left.sub right).norm
      ((hi.add hj).add (integrable_finsetSum s hk)) ?_)
  intro x
  simp only [Real.norm_eq_abs]
  refine (mul_error ((UnitFun.prod s hu).abs_le x) ((hG'.mul hH').abs_le x)).trans ?_
  exact add_le_add (mul_error (hH.abs_le x) (hG'.abs_le x))
    (prod_error s _ _ (fun i => (hu i).abs_le x) (fun i => (hv i).abs_le x))

omit [IsFiniteMeasure μ] in
/-- An iterate of a measure-preserving map retains the same bound on
the density of a coordinate marginal. -/
theorem controlled {ν : Measure Z} [IsFiniteMeasure ν] {S : Z → Z}
    (hS : MeasurePreserving S ν ν) {q : X → Z} (hq : Measurable q)
    {C : ℕ} (hm : μ.map q ≤ (C : ℝ≥0∞) • ν)
    {u v : Z → ℝ} (hu : UnitFun u) (hv : UnitFun v) (m : ℕ) :
    error μ (fun x => u (S^[m] (q x))) (fun x => v (S^[m] (q x))) ≤
      C * error ν u v := by
  let D (z : Z) := |u z - v z|
  have hd : Measurable D := (hu.meas.sub hv.meas).abs
  have hi : Integrable D ν := (hu.integrable.sub hv.integrable).abs
  have hT := hS.iterate m
  have hdm : Measurable (fun z => D (S^[m] z)) := hd.comp hT.measurable
  have id : (∫ z, D (S^[m] z) ∂ν) = ∫ z, D z ∂ν := by
    rw [← integral_map hT.measurable.aemeasurable hd.aestronglyMeasurable, hT.map_eq]
  change (∫ x, D (S^[m] (q x)) ∂μ) ≤ C * ∫ z, D z ∂ν
  rw [← integral_map hq.aemeasurable hdm.aestronglyMeasurable]
  refine (integral_mono_measure hm (Eventually.of_forall fun _ => abs_nonneg _)
    ((hT.integrable_comp_of_integrable hi).smul_measure (by finiteness))).trans_eq ?_
  rw [integral_smul_measure,ENNReal.toReal_natCast,smul_eq_mul,id]

variable {r : ℕ} {ν : Measure Z} [IsFiniteMeasure ν]
    {ξ : Measure (Fin (r+1) → Z)} [IsFiniteMeasure ξ]
    {C : Fin (r+1) → ℕ} {S : Z → Z}
    {G G' : (Fin (r+1) → Z) → ℝ} {h h' : Z → ℝ}
    {g g' : Fin r → Z → ℝ}

/-- The i-th marginal of ξ is dominated by Cᵢ times ν. -/
def Marginals (ξ : Measure (Fin (r+1) → Z)) (ν : Measure Z) (C : Fin (r+1) → ℕ) : Prop :=
  ∀ i, ξ.map (fun y => y i) ≤ (C i : ℝ≥0∞) • ν

/-- Integral before the change of variables. The first orbit factor
is evaluated at the fixed base point, outside the joining. -/
def before (S : Z → Z) (a : ℕ) (c : Fin r → ℕ) (z : Z)
    (ξ : Measure (Fin (r+1) → Z)) (G : (Fin (r+1) → Z) → ℝ)
    (h : Z → ℝ) (g : Fin r → Z → ℝ) (n : ℕ) : ℝ :=
  ∫ y, G y * h (S^[a*n] z) * ∏ i, g i (S^[c i*n] (y 0)) ∂ξ

/-- Integral after the change of variables. Each factor is now
evaluated on its own coordinate of the joining. -/
def after (S : Z → Z) (a : ℕ) (c : Fin r → ℕ)
    (ξ : Measure (Fin (r+1) → Z)) (G : (Fin (r+1) → Z) → ℝ)
    (h : Z → ℝ) (g : Fin r → Z → ℝ) (n : ℕ) : ℝ :=
  ∫ y, G y * h (S^[a*n] (y 0)) * ∏ i, g i (S^[c i*n] (y i.succ)) ∂ξ

/-- The untranslated weight may also be an arbitrary sequence in [0,1]. -/
def weighted (S : Z → Z) (c : Fin r → ℕ) (ξ : Measure (Fin (r+1) → Z))
    (G : (Fin (r+1) → Z) → ℝ) (b : ℕ → ℝ) (g : Fin r → Z → ℝ) (n : ℕ) : ℝ :=
  ∫ y, G y * b n * ∏ i, g i (S^[c i*n] (y 0)) ∂ξ

theorem weighted_error (hS : MeasurePreserving S ν ν) (hm : Marginals ξ ν C)
    (c : Fin r → ℕ) (b : ℕ → ℝ)
    (hG : UnitFun G) (hG' : UnitFun G') (hb : ∀ n, b n ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ i, UnitFun (g i)) (hg' : ∀ i, UnitFun (g' i)) (n : ℕ) :
    |weighted S c ξ G b g n - weighted S c ξ G' b g' n| ≤
      error ξ G G' + ∑ i, (C 0:ℝ) * error ν (g i) (g' i) := by
  let p (y : Fin (r+1) → Z) := b n
  have hp : UnitFun p := ⟨measurable_const, fun _ => hb n⟩
  have hq (i : Fin r) :
      Measurable (fun y : Fin (r+1) → Z => S^[c i*n] (y 0)) :=
    (hS.measurable.iterate _).comp (measurable_pi_apply 0)
  have he := integral_error (μ:=ξ) univ hG hG' hp hp
    (fun i => (hg i).comp (hq i)) (fun i => (hg' i).comp (hq i))
  rw [show error ξ p p = 0 by simp [error], add_zero] at he
  exact he.trans (add_le_add le_rfl (sum_le_sum fun i _ =>
    controlled hS (measurable_pi_apply 0) (hm 0) (hg i) (hg' i) _))

theorem before_error (hS : MeasurePreserving S ν ν) (hm : Marginals ξ ν C)
    (a : ℕ) (c : Fin r → ℕ) (z : Z)
    (hG : UnitFun G) (hG' : UnitFun G') (hh : UnitFun h)
    (hg : ∀ i, UnitFun (g i)) (hg' : ∀ i, UnitFun (g' i)) (n : ℕ) :
    |before S a c z ξ G h g n - before S a c z ξ G' h g' n| ≤
      error ξ G G' + ∑ i, (C 0:ℝ) * error ν (g i) (g' i) :=
  weighted_error hS hm c (fun m => h (S^[a*m] z)) hG hG' (fun _ => hh.bound _) hg hg' n

theorem after_error (hS : MeasurePreserving S ν ν) (hm : Marginals ξ ν C)
    (a : ℕ) (c : Fin r → ℕ)
    (hG : UnitFun G) (hG' : UnitFun G') (hh : UnitFun h) (hh' : UnitFun h')
    (hg : ∀ i, UnitFun (g i)) (hg' : ∀ i, UnitFun (g' i)) (n : ℕ) :
    |after S a c ξ G h g n - after S a c ξ G' h' g' n| ≤
      error ξ G G' + C 0 * error ν h h' +
        ∑ i, (C i.succ:ℝ) * error ν (g i) (g' i) := by
  have hp : Measurable (fun y : Fin (r+1) → Z => S^[a*n] (y 0)) :=
    (hS.measurable.iterate _).comp (measurable_pi_apply 0)
  have hq (i : Fin r) :
      Measurable (fun y : Fin (r+1) → Z => S^[c i*n] (y i.succ)) :=
    (hS.measurable.iterate _).comp (measurable_pi_apply i.succ)
  have he := integral_error (μ:=ξ) univ hG hG' (hh.comp hp) (hh'.comp hp)
    (fun i => (hg i).comp (hq i)) (fun i => (hg' i).comp (hq i))
  refine he.trans (add_le_add (add_le_add le_rfl ?_) (sum_le_sum fun i _ => ?_))
  · exact controlled hS (measurable_pi_apply 0) (hm 0) hh hh' _
  · exact controlled hS (measurable_pi_apply i.succ) (hm i.succ) (hg i) (hg' i) _

def avg (l u : ℕ) (v : ℕ → ℝ) :=
  (∑ n ∈ Ioc l u, v n) / ((Ioc l u).card:ℝ)

/-- The estimate also covers an empty interval. -/
lemma avg_error (l u : ℕ) {v w : ℕ → ℝ} {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ n, |v n - w n| ≤ ε) :
    |avg l u v - avg l u w| ≤ ε := by
  let F := Ioc l u
  by_cases hF : F.card = 0
  · simp only [avg,show (Ioc l u).card = 0 from hF, Nat.cast_zero,div_zero,sub_self,abs_zero]
    exact he
  have hp : (0:ℝ) < F.card := by exact_mod_cast Nat.pos_of_ne_zero hF
  unfold avg
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_comm]
  simpa only [nsmul_eq_mul] using
    (sum_le_card_nsmul F (fun n => |v n - w n|) ε (fun n _ => h n))

variable [TopologicalSpace Z] [BorelSpace Z] [CompactSpace Z]
  [SecondCountableTopology Z] [TopologicalSpace.MetrizableSpace Z]

/-- One choice of continuous approximants works on every interval.
The first average still uses the original pointwise weight b. -/
theorem weighted_pair (hS : MeasurePreserving S ν ν) (hm : Marginals ξ ν C)
    (a : ℕ) (c : Fin r → ℕ) (b : ℕ → ℝ) (hb : ∀ n, b n ∈ Set.Icc (0:ℝ) 1)
    (hG : UnitFun G) (hh : UnitFun h)
    (hg : ∀ i, UnitFun (g i)) {ε : ℝ} (he : 0 < ε) :
    ∃ (G' : (Fin (r+1) → Z) → ℝ) (h' : Z → ℝ) (g' : Fin r → Z → ℝ),
      Continuous G' ∧ Continuous h' ∧ (∀ i, Continuous (g' i)) ∧
      UnitFun G' ∧ UnitFun h' ∧ (∀ i, UnitFun (g' i)) ∧
      (C 0:ℝ) * error ν h h' ≤ ε ∧
      ∀ l u : ℕ,
        |avg l u (weighted S c ξ G b g) - avg l u (weighted S c ξ G' b g')| ≤ ε ∧
        |avg l u (after S a c ξ G h g) - avg l u (after S a c ξ G' h' g')| ≤ ε := by
  let M := 1 + (C 0:ℝ) + (∑ _i : Fin r, (C 0:ℝ)) + ∑ i : Fin r, (C i.succ:ℝ)
  have hmpos : 0 < M := by unfold M; positivity
  let d := ε / M
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨G',hcG,hG',hGe⟩ := continuous_approx (μ:=ξ) hG hd
  obtain ⟨h',hch,hh',hhe⟩ := continuous_approx (μ:=ν) hh hd
  choose g' hcg hg' hge using fun i => continuous_approx (μ:=ν) (hg i) hd
  have heq : d + C 0 * d + (∑ _i : Fin r, C 0 * d) +
      (∑ i : Fin r, C i.succ * d) = ε := by
    have h : M * d = ε := mul_div_cancel₀ ε hmpos.ne'
    unfold M at h
    rwa [add_mul,add_mul,add_mul,one_mul,sum_mul,sum_mul] at h
  have h0 : 0 ≤ (∑ _i : Fin r, C 0 * d) := by positivity
  have h1 : 0 ≤ (∑ i : Fin r, C i.succ * d) := by positivity
  have h2 : 0 ≤ C 0 * d := by positivity
  have h3 := mul_le_mul_of_nonneg_left hhe (Nat.cast_nonneg (α:=ℝ) (C 0))
  refine ⟨G',h',g',hcG,hch,hcg,hG',hh',hg',h3.trans (by linarith),?_⟩
  intro l u
  constructor
  · apply avg_error _ _ he.le
    intro n
    refine (weighted_error hS hm c b hG hG' hb hg hg' n).trans ?_
    have hg0 := sum_le_sum (s:=univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (hge i) (Nat.cast_nonneg (α:=ℝ) (C 0)))
    linarith
  · apply avg_error _ _ he.le
    intro n
    refine (after_error hS hm a c hG hG' hh hh' hg hg' n).trans ?_
    have hg1 := sum_le_sum (s:=univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (hge i) (Nat.cast_nonneg (α:=ℝ) (C i.succ)))
    linarith

/-- One choice of continuous approximants works on every interval.
The first average still uses the original pointwise weight h. -/
theorem continuous_pair (hS : MeasurePreserving S ν ν) (hm : Marginals ξ ν C)
    (a : ℕ) (c : Fin r → ℕ) (z : Z) (hG : UnitFun G) (hh : UnitFun h)
    (hg : ∀ i, UnitFun (g i)) {ε : ℝ} (he : 0 < ε) :
    ∃ (G' : (Fin (r+1) → Z) → ℝ) (h' : Z → ℝ) (g' : Fin r → Z → ℝ),
      Continuous G' ∧ Continuous h' ∧ (∀ i, Continuous (g' i)) ∧
      UnitFun G' ∧ UnitFun h' ∧ (∀ i, UnitFun (g' i)) ∧
      (C 0:ℝ) * error ν h h' ≤ ε ∧
      ∀ l u : ℕ,
        |avg l u (before S a c z ξ G h g) - avg l u (before S a c z ξ G' h g')| ≤ ε ∧
        |avg l u (after S a c ξ G h g) - avg l u (after S a c ξ G' h' g')| ≤ ε :=
  weighted_pair hS hm a c (fun m => h (S^[a*m] z)) (fun _ => hh.bound _) hG hh hg he

/-- This hypothesis isolates the estimate for the orbit of the distinguished
point. L¹ approximation on the joining alone cannot control that orbit. -/
def Anchor (ν : Measure Z) (ξ : Measure (Fin (r+1) → Z)) (C : Fin (r+1) → ℕ)
    (S : Z → Z) (a : ℕ) (c : Fin r → ℕ) (z : Z) (b : ℕ → ℝ)
    (h : Z → ℝ) (l u : ℕ → ℕ) : Prop :=
  ∀ (G' : (Fin (r+1) → Z) → ℝ) (h' : Z → ℝ) (g' : Fin r → Z → ℝ),
    Continuous G' → Continuous h' → (∀ i, Continuous (g' i)) →
    UnitFun G' → UnitFun h' → (∀ i, UnitFun (g' i)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
      |avg (l N) (u N) (weighted S c ξ G' b g') -
       avg (l N) (u N) (before S a c z ξ G' h' g')| ≤ (C 0:ℝ) * error ν h h' + ε

/-- The comparison for measurable factors follows from the comparison
for continuous factors and the separate estimate at the distinguished point. -/
theorem comparison_of_continuous (hS : MeasurePreserving S ν ν) (hm : Marginals ξ ν C)
    (a : ℕ) (c : Fin r → ℕ) (z : Z) (b : ℕ → ℝ) (hb : ∀ n, b n ∈ Set.Icc (0:ℝ) 1)
    (hG : UnitFun G) (hh : UnitFun h) (hg : ∀ i, UnitFun (g i)) (l u : ℕ → ℕ)
    (ha : Anchor ν ξ C S a c z b h l u)
    (hc : ∀ (G' : (Fin (r+1) → Z) → ℝ) (h' : Z → ℝ) (g' : Fin r → Z → ℝ),
      Continuous G' → Continuous h' → (∀ i, Continuous (g' i)) →
      Tendsto (fun N => avg (l N) (u N) (before S a c z ξ G' h' g') -
        avg (l N) (u N) (after S a c ξ G' h' g')) atTop (𝓝 0)) :
    Tendsto (fun N => avg (l N) (u N) (weighted S c ξ G b g) -
      avg (l N) (u N) (after S a c ξ G h g)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : 0 < ε/6 := by positivity
  obtain ⟨G',h',g',hcG,hch,hcg,hG',hh',hg',he,hpair⟩ :=
    weighted_pair hS hm a c b hb hG hh hg hd
  have hf := ha G' h' g' hcG hch hcg hG' hh' hg' (ε/6) hd
  have ht := Metric.tendsto_nhds.mp (hc G' h' g' hcG hch hcg) (ε/6) hd
  filter_upwards [hf,ht] with N hN hN'
  obtain ⟨h1,h2⟩ := hpair (l N) (u N)
  rw [Real.dist_eq,sub_zero] at hN' ⊢
  rw [abs_le] at h1 h2 hN
  rw [abs_lt] at hN' ⊢
  constructor <;> linarith only [hε,he,h1,h2,hN,hN']

end
end BLMS.Approx

/-!
# Changing the distinguished orbit weight

The interval average is taken inside the integral before taking absolute
values. Domination of the first marginal then reduces the comparison to a
single average on the base probability space.
-/

namespace BLMS.Approx
open Filter Finset MeasureTheory Topology
open scoped Classical ENNReal
noncomputable section

variable {Z : Type*} [MeasurableSpace Z] {r : ℕ} {ν : Measure Z} [IsProbabilityMeasure ν]
    {ξ : Measure (Fin (r+1) → Z)} [IsProbabilityMeasure ξ]
    {C : Fin (r+1) → ℕ} {S : Z → Z} {G : (Fin (r+1) → Z) → ℝ} {g : Fin r → Z → ℝ}

private lemma anchor_mem {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {q : X → Z} (hq : Measurable q) (hS : Measurable S) (c : Fin r → ℕ)
    (b : ℕ → ℝ) (hg : ∀ i, UnitFun (g i)) (l u : ℕ) :
    MemLp (fun x => avg l u (fun n => b n * ∏ i, g i (S^[c i*n] (q x)))) 2 μ := by
  have hrow (n : ℕ) : UnitFun (fun x => ∏ i, g i (S^[c i*n] (q x))) :=
    UnitFun.prod univ fun i => (hg i).comp ((hS.iterate _).comp hq)
  have hi (n : ℕ) : MemLp (fun x => ∏ i, g i (S^[c i*n] (q x))) 2 μ :=
    MemLp.of_bound (hrow n).meas.aestronglyMeasurable 1
      (.of_forall fun x => by rw [Real.norm_eq_abs]; exact (hrow n).abs_le x)
  simp only [avg, div_eq_mul_inv]
  exact (memLp_finsetSum (Ioc l u) (fun n _ => (hi n).const_mul (b n))).mul_const _

private lemma anchor_formula (hS : Measurable S) (c : Fin r → ℕ) (b : ℕ → ℝ)
    (hG : UnitFun G) (hg : ∀ i, UnitFun (g i)) (l u : ℕ) :
    avg l u (weighted S c ξ G b g) =
      ∫ y, G y * avg l u (fun n => b n * ∏ i, g i (S^[c i*n] (y 0))) ∂ξ := by
  have hi (n : ℕ) (_ : n ∈ Ioc l u) : Integrable
      (fun y => G y * b n * ∏ i, g i (S^[c i*n] (y 0))) ξ := by
    have hr : UnitFun (fun y : Fin (r+1) → Z => ∏ i, g i (S^[c i*n] (y 0))) :=
      UnitFun.prod univ fun i => (hg i).comp ((hS.iterate _).comp (measurable_pi_apply 0))
    exact (hG.integrable.mul_const (b n)).mul_bdd hr.meas.aestronglyMeasurable
      (.of_forall fun y => by rw [Real.norm_eq_abs]; exact hr.abs_le y)
  unfold avg weighted
  rw [← integral_finsetSum _ hi, ← integral_div]
  congr 1
  ext y
  rw [← mul_div_assoc,mul_sum]
  simp only [mul_assoc]

/-- The cost of replacing the orbit weight is controlled by an L¹ norm.
The weights b and b' may be arbitrary real sequences. -/
theorem anchor_bound (hS : MeasurePreserving S ν ν) (hm : Marginals ξ ν C)
    (c : Fin r → ℕ) (b b' : ℕ → ℝ) (hG : UnitFun G) (hg : ∀ i, UnitFun (g i)) (l u : ℕ) :
    |avg l u (weighted S c ξ G b g) - avg l u (weighted S c ξ G b' g)| ≤
      (C 0:ℝ) * ∫ x, |avg l u (fun n => (b n - b' n) * ∏ i, g i (S^[c i*n] x))| ∂ν := by
  let R (d : ℕ → ℝ) (x : Z) := avg l u (fun n => d n * ∏ i, g i (S^[c i*n] x))
  let d (n : ℕ) := b n - b' n
  let q (y : Fin (r+1) → Z) := y 0
  have hq : Measurable q := measurable_pi_apply _
  have hr (w) : Integrable (fun y => R w (q y)) ξ :=
    (anchor_mem ξ hq hS.measurable c w hg l u).integrable (by norm_num)
  have hi (w) : Integrable (fun y => G y * R w (q y)) ξ :=
    (hr w).bdd_mul hG.meas.aestronglyMeasurable
      (.of_forall fun y => by rw [Real.norm_eq_abs]; exact hG.abs_le y)
  have hid : (fun y => G y * R b (q y) - G y * R b' (q y)) =
      (fun y => G y * R d (q y)) := by
    funext y
    simp only [R, d, avg, sub_mul, sum_sub_distrib, sub_div, mul_sub]
  have hnv : Integrable (R d) ν :=
    (anchor_mem ν measurable_id hS.measurable c d hg l u).integrable (by norm_num)
  have hd : Measurable (R d) := by
    refine Measurable.div_const (Finset.measurable_sum _ fun n _ => ?_) _
    exact measurable_const.mul (Finset.measurable_prod (f := fun i x => g i (S^[c i*n] x)) univ fun i _ =>
      (hg i).meas.comp (hS.measurable.iterate (c i*n)))
  rw [anchor_formula hS.measurable c b hG hg, anchor_formula hS.measurable c b' hG hg]
  change |(∫ y, G y * R b (q y) ∂ξ) - (∫ y, G y * R b' (q y) ∂ξ)| ≤
    (C 0:ℝ) * ∫ x, |R d x| ∂ν
  rw [← integral_sub (hi b) (hi b'), hid, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ y, |R d (q y)| ∂ξ := by
      apply integral_mono (hi d).norm (hr d).abs
      intro y
      simp only [Real.norm_eq_abs,abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hG.abs_le y)
    _ = ∫ x, |R d x| ∂(ξ.map q) := (integral_map hq.aemeasurable hd.abs.aestronglyMeasurable).symm
    _ ≤ ∫ x, |R d x| ∂((C 0:ℝ≥0∞) • ν) :=
      integral_mono_measure (hm 0) (.of_forall fun _ => abs_nonneg _)
        (hnv.abs.smul_measure (by finiteness))
    _ = _ := by rw [integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul]

/-- On a probability space the L² norm also bounds the cost. -/
theorem anchor_bound_L2 (hS : MeasurePreserving S ν ν) (hm : Marginals ξ ν C)
    (c : Fin r → ℕ) (b b' : ℕ → ℝ) (hG : UnitFun G) (hg : ∀ i, UnitFun (g i)) (l u : ℕ) :
    |avg l u (weighted S c ξ G b g) - avg l u (weighted S c ξ G b' g)| ≤
      (C 0:ℝ) * Real.sqrt (∫ x, (avg l u
        (fun n => (b n - b' n) * ∏ i, g i (S^[c i*n] x)))^2 ∂ν) := by
  let R (x : Z) := avg l u (fun n => (b n - b' n) * ∏ i, g i (S^[c i*n] x))
  have hR : MemLp R 2 ν := anchor_mem ν measurable_id hS.measurable c (fun n => b n-b' n) hg l u
  apply (anchor_bound hS hm c b b' hG hg l u).trans
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (Nat.cast_nonneg _)
  have hv := ProbabilityTheory.variance_nonneg |R| ν
  rw [ProbabilityTheory.variance_eq_sub hR.abs] at hv
  simp only [Pi.pow_apply, Pi.abs_apply, sq_abs] at hv
  exact sub_nonneg.mp hv
end
end BLMS.Approx

namespace BLMS.Approx

open Finset MeasureTheory Weighted.HostKra
open scoped InnerProductSpace
noncomputable section

variable {Z : Type*} [MeasurableSpace Z] {r : ℕ}
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {ξ : Measure (Fin (r+1) → Z)} [IsProbabilityMeasure ξ]
    {C : Fin (r+1) → ℕ} {S : Z → Z} {G : (Fin (r+1) → Z) → ℝ} {g : Fin r → Z → ℝ}

def obs (g : Z → ℝ) (hg : UnitFun g) : Obs Z := ⟨g, hg.meas, hg.abs_le⟩

/-- The natural interval average in L² agrees almost everywhere with the
pointwise average. This also applies to an empty interval. -/
theorem natMean_ae (c : Fin r → ℕ) (b : ℕ → ℝ) (hg : ∀ i, UnitFun (g i))
    (l u : ℕ → ℕ) (N : ℕ) (U : Action ν)
    (hU : ∀ (n : ℕ) (x : Z), U.op n x = S^[n] x) :
    (natMean U l u univ (fun i => (c i : ℤ)) (fun i => obs (g i) (hg i)) b N : Z → ℝ)
      =ᵐ[ν] fun x => avg (l N) (u N) (fun n => b n * ∏ i, g i (S^[c i*n] x)) := by
  let F := Ioc (l N) (u N)
  let R (n : ℕ) := row U univ (fun i => (c i : ℤ)) (fun i => obs (g i) (hg i)) n
  let V (n : ℕ) := b n • vec ν (R n)
  have hV : ∀ᵐ x ∂ν, ∀ n : ℕ, V n x = b n * ∏ i, g i (S^[c i*n] x) := by
    apply ae_all_iff.mpr
    intro n
    have he : (vec ν (R n) : Z → ℝ) =ᵐ[ν] (R n).val := MemLp.coeFn_toLp _
    filter_upwards [Lp.coeFn_smul (b n) (vec ν (R n)), he] with x hx hx'
    unfold V
    rw [hx, Pi.smul_apply, hx', smul_eq_mul]
    simp only [R, row, obs, ← Nat.cast_mul, hU]
  change (((F.card : ℝ)⁻¹ • ∑ n ∈ F, V n : Lp ℝ 2 ν) : Z → ℝ) =ᵐ[ν] _
  filter_upwards [Lp.coeFn_smul (F.card : ℝ)⁻¹ (∑ n ∈ F, V n),
    Lp.coeFn_finsetSum F V, hV] with x hx hsum hv
  rw [hx, Pi.smul_apply, hsum, Finset.sum_apply x F (fun i => (V i : Z → ℝ)),
    smul_eq_mul, avg, div_eq_inv_mul]
  exact congrArg _ (sum_congr rfl fun n _ => hv n)

/-- The error caused by changing the weight is controlled by the norm
of the corresponding average on the base system. -/
theorem anchor_bound_natMean
    (hS : MeasurePreserving S ν ν) (hm : Marginals ξ ν C)
    (c : Fin r → ℕ) (b b' : ℕ → ℝ) (hG : UnitFun G) (hg : ∀ i, UnitFun (g i))
    (l u : ℕ → ℕ) (N : ℕ) (U : Action ν)
    (hU : ∀ (n : ℕ) (x : Z), U.op n x = S^[n] x) :
    |avg (l N) (u N) (weighted S c ξ G b g) - avg (l N) (u N) (weighted S c ξ G b' g)| ≤
    (C 0 : ℝ) * ‖natMean U l u univ (fun i => (c i : ℤ)) (fun i => obs (g i) (hg i))
      (fun n => b n - b' n) N‖ := by
  apply (anchor_bound_L2 hS hm c b b' hG hg (l N) (u N)).trans_eq
  congr 1
  let W := natMean U l u univ (fun i => (c i : ℤ)) (fun i => obs (g i) (hg i))
    (fun n => b n - b' n) N
  have he : (∫ x, (avg (l N) (u N) (fun n =>
      (b n - b' n) * ∏ i, g i (S^[c i*n] x)))^2 ∂ν) = ‖W‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [natMean_ae c (fun n => b n - b' n) hg l u N U hU] with x hx
    unfold W
    rw [Real.inner_apply, hx, pow_two]
  rw [he, Real.sqrt_sq (norm_nonneg _)]

end
end BLMS.Approx


/-!
# Approximation of the orbit factor

Only the two continuous approximants are evaluated along the generic
orbit. Their mean absolute difference is controlled by the two L¹
errors of approximation of the same measurable function.
-/

namespace BLMS.Approx
open Filter Finset MeasureTheory Topology
open scoped Classical ENNReal
noncomputable section

variable {X Z : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {μ : Measure X} {ν : Measure Z} [IsProbabilityMeasure ν]
    {r : ℕ} {ξ : Measure (Fin (r+1) → Z)} [IsProbabilityMeasure ξ]

private lemma orbit_factor (S : Z → Z) (hs : Continuous S) (a : ℕ) (c : Fin r → ℕ) (z : Z)
    {G : (Fin (r+1) → Z) → ℝ} {g : Fin r → Z → ℝ} {k h' : Z → ℝ}
    (hG : UnitFun G) (hg : ∀ i, UnitFun (g i))
    (hk : UnitFun k) (hh' : UnitFun h') (n : ℕ) :
    |before S a c z ξ G k g n - before S a c z ξ G h' g n| ≤
      |k (S^[a*n] z) - h' (S^[a*n] z)| := by
  let p (y : Fin (r+1) → Z) := k (S^[a*n] z)
  let p' (y : Fin (r+1) → Z) := h' (S^[a*n] z)
  have hp : UnitFun p := ⟨measurable_const, fun _ => hk.bound _⟩
  have hp' : UnitFun p' := ⟨measurable_const, fun _ => hh'.bound _⟩
  have hv (i : Fin r) :
      UnitFun (fun y : Fin (r+1) → Z => g i (S^[c i*n] (y 0))) :=
    (hg i).comp ((hs.iterate _).measurable.comp (measurable_pi_apply 0))
  refine (integral_error (μ:=ξ) univ hG hG hp hp' hv hv).trans ?_
  simp [error,p,p']

private lemma orbit_integral (π : X → Z) (hπ : Continuous π)
    (D : ℕ) (hm : μ.map π ≤ (D:ℝ≥0∞) • ν)
    {h k h' : Z → ℝ} (hh : UnitFun h) (hk : UnitFun k) (hh' : UnitFun h') :
    (∫ y, |k (π y) - h' (π y)| ∂μ) ≤ (D:ℝ) * (error ν h k + error ν h h') := by
  have hi : Integrable (fun y => |k y - h' y|) ν := (hk.integrable.sub hh'.integrable).abs
  have hj : Integrable (fun y => |h y - k y|) ν := (hh.integrable.sub hk.integrable).abs
  have hl : Integrable (fun y => |h y - h' y|) ν := (hh.integrable.sub hh'.integrable).abs
  rw [← integral_map (f := fun y => |k y - h' y|) hπ.measurable.aemeasurable (hk.meas.sub hh'.meas).abs.aestronglyMeasurable]
  refine (integral_mono_measure hm (Eventually.of_forall fun _ => abs_nonneg _)
    (hi.smul_measure (by finiteness))).trans ?_
  rw [integral_smul_measure,ENNReal.toReal_natCast,smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold error
  rw [← integral_add hj hl]
  apply integral_mono hi (hj.add hl)
  intro y
  change |k y - h' y| ≤ |h y - k y| + |h y - h' y|
  rw [abs_sub_comm (h y) (k y)]
  exact abs_sub_le _ _ _

/-- The orbit error has no dependence on the starting point of the intervals.
The coefficient D is the domination constant of the projected measure. -/
theorem orbit_error [IsProbabilityMeasure μ] (T : Weighted.HostKra.Action μ) (x : X) (l u : ℕ → ℕ)
    (hgen : ∀ f : X → ℝ, Continuous f → Tendsto (fun N =>
      (∑ n ∈ Ioc (l N) (u N), f (T.op n x)) / ((Ioc (l N) (u N)).card : ℝ))
        atTop (𝓝 (∫ y, f y ∂μ)))
    (S : Z → Z) (hs : Continuous S) (a : ℕ) (c : Fin r → ℕ) (z : Z)
    (π : X → Z) (hπ : Continuous π) (ho : ∀ n : ℕ, π (T.op n x) = S^[a*n] z)
    (D : ℕ) (hm : μ.map π ≤ (D:ℝ≥0∞) • ν)
    {G : (Fin (r+1) → Z) → ℝ} {g : Fin r → Z → ℝ} {h k h' : Z → ℝ}
    (hG : UnitFun G) (hg : ∀ i, UnitFun (g i))
    (hh : UnitFun h) (hk : UnitFun k) (hh' : UnitFun h')
    (hkc : Continuous k) (hhc : Continuous h') {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop,
      |avg (l N) (u N) (before S a c z ξ G k g) - avg (l N) (u N) (before S a c z ξ G h' g)| ≤
        (D:ℝ) * (error ν h k + error ν h h') + ε := by
  let f (y : X) := |k (π y) - h' (π y)|
  have hf : Continuous f := ((hkc.comp hπ).sub (hhc.comp hπ)).abs
  have hlim := hgen f hf
  have hb : (∫ y, f y ∂μ) < (D:ℝ) * (error ν h k + error ν h h') + ε :=
    (orbit_integral π hπ D hm hh hk hh').trans_lt (lt_add_of_pos_right _ he)
  filter_upwards [hlim.eventually_lt_const hb] with N hN
  refine le_trans ?_ hN.le
  unfold avg
  rw [div_sub_div_same, ← sum_sub_distrib, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤
    (Ioc (l N) (u N)).card)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro n _
  unfold f
  rw [ho n]
  exact orbit_factor S hs a c z hG hg hk hh' n

end
end BLMS.Approx


/-! # The estimate at the distinguished point -/
namespace BLMS.Approx
open Filter Finset MeasureTheory Topology Weighted.HostKra
open scoped Classical ENNReal
noncomputable section

variable {X Z : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [MeasurableSpace Z] [TopologicalSpace Z] [BorelSpace Z]
    [CompactSpace Z] [TopologicalSpace.MetrizableSpace Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Z} [IsProbabilityMeasure ν]
    {r : ℕ} {ξ : Measure (Fin (r+1) → Z)} [IsProbabilityMeasure ξ]
    {C : Fin (r+1) → ℕ} {S : Z → Z}

def residual {p : X → Z} (hp : Measurable p) {f : X → ℝ} {h : Z → ℝ}
    (hf : UnitFun f) (hh : UnitFun h) : Obs X :=
  ⟨fun x => f x - h (p x),hf.meas.sub (hh.meas.comp hp),fun x => by
    obtain ⟨a,b⟩ := hf.bound x
    obtain ⟨c,d⟩ := hh.bound (p x)
    rw [abs_le]
    constructor <;> linarith⟩

theorem small_residual (T : Action μ) {p : X → Z} (hp : Continuous p)
    (hS : MeasurePreserving S ν ν) (D : ℕ) (hd : μ.map p ≤ (D:ℝ≥0∞) • ν)
    {f : X → ℝ} {h : Z → ℝ} (hf : UnitFun f) (hh : UnitFun h)
    (k : ℕ) (hk : 0 < k) (hz : seminorm T k (residual hp.measurable hf hh) = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (g : Z → ℝ) (hg : UnitFun g), Continuous g ∧ error ν h g ≤ ε ∧
      seminorm T k (residual hp.measurable hf hg) ≤ ε := by
  have hex (n : ℕ) := continuous_approx (μ := ν) hh
    (by positivity : 0 < 1/((n:ℝ)+1))
  choose g hgc hg hge using hex
  let R (n : ℕ) := residual hp.measurable hf (hg n)
  let F := residual hp.measurable hf hh
  have ht : Tendsto (fun n => error ν h (g n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => error_nonneg _ _ _) hge tendsto_one_div_add_atTop_nhds_zero_nat
  have hdiff : Tendsto (fun n => ∫ y, |F y - R n y| ∂μ) atTop (𝓝 0) := by
    have ht' := ht.const_mul (D:ℝ)
    rw [mul_zero] at ht'
    refine squeeze_zero (fun n => integral_nonneg (fun y => abs_nonneg _)) (fun n => ?_) ht'
    refine le_trans ?_ (controlled hS hp.measurable hd hh (hg n) 0)
    apply le_of_eq
    apply integral_congr_ae
    refine .of_forall fun y => ?_
    change |f y - h (p y) - (f y - g n (p y))| = |h (p y) - g n (p y)|
    rw [show f y - h (p y) - (f y - g n (p y)) = g n (p y) - h (p y) by ring,
      abs_sub_comm]
  have hlim := seminorm_limit T R k hk hz hdiff
  obtain ⟨n,h₁,h₂⟩ := ((ht.eventually (gt_mem_nhds he)).and
    (hlim.eventually (gt_mem_nhds he))).exists
  exact ⟨g n,hg n,hgc n,h₁.le,h₂.le⟩

/-- The original orbit is tested only on continuous functions.
The condition on the measurable residual is on the source measure. -/
theorem anchor_of_zero (T : Action μ) (ht : ∀ n : ℕ, Continuous (T.op n))
    (U : Action ν) (hU : ∀ (n : ℕ) (y : Z), U.op n y = S^[n] y)
    (hS : MeasurePreserving S ν ν) (hs : Continuous S)
    (hm : Marginals ξ ν C) (x : X) (l u : ℕ → ℕ)
    (hlen : Tendsto (fun N => u N - l N) atTop atTop)
    (hgen : ∀ d : X → ℝ, Continuous d → Tendsto (fun N =>
      (∑ n ∈ Ioc (l N) (u N), d (T.op n x)) / ((Ioc (l N) (u N)).card : ℝ))
        atTop (𝓝 (∫ y, d y ∂μ)))
    (a : ℕ) (c : Fin r → ℕ) (z : Z)
    (p : X → Z) (hp : Continuous p) (ho : ∀ n : ℕ, p (T.op n x) = S^[a*n] z)
    (hd : μ.map p ≤ (C 0:ℝ≥0∞) • ν) {f : X → ℝ} {h : Z → ℝ}
    (hf : UnitFun f) (hfc : Continuous f) (hh : UnitFun h)
    (hz : seminorm T (r+1) (residual hp.measurable hf hh) = 0) :
    Anchor ν ξ C S a c z (fun n : ℕ => f (T.op n x)) h l u := by
  intro G h' g _ hhc _ hG hh' hg ε he
  let δ := ε / (6 * (C 0:ℝ) + 1)
  have hd' : 0 < δ := by unfold δ; positivity
  have heq : δ * (6 * (C 0:ℝ) + 1) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨k,hk,hkc,hke,hkn⟩ := small_residual T hp hS (C 0) hd hf hh
    (r+1) (Nat.succ_pos r) hz hd'
  let R := residual hp.measurable hf hk
  have hrc : Continuous R.val := hfc.sub (hkc.comp hp)
  let b (n : ℕ) := f (T.op n x)
  let b' (n : ℕ) := k (S^[a*n] z)
  have eb : (fun n : ℕ => b n - b' n) = (fun n : ℕ => R (T.op n x)) := by
    funext n
    change f (T.op n x) - k (S^[a*n] z) = f (T.op n x) - k (p (T.op n x))
    rw [ho]
  have hc := cube_generic_of_continuous T ht l u x hgen (univ : Finset (Fin r)).card R hrc
  have he₁ := anchor_bound_Ioc T U l u hlen univ (fun i => (c i:ℤ)) R
    (fun i => obs (g i) (hg i)) (fun n : ℕ => R (T.op n x)) (fun _ => R.bound _) hc δ hd'
  have he₂ := orbit_error (ξ:=ξ) T x l u hgen S hs a c z p hp ho (C 0) hd
    hG hg hh hk hh' hkc hhc hd'
  filter_upwards [he₁,he₂] with N hn hn'
  have hN := anchor_bound_natMean hS hm c b b' hG hg l u N U hU
  rw [eb] at hN
  have h0 : 0 ≤ (C 0:ℝ) := Nat.cast_nonneg _
  have hsum := hN.trans (mul_le_mul_of_nonneg_left hn h0)
  simp only [card_univ,Fintype.card_fin] at hsum
  refine (abs_sub_le _ (avg (l N) (u N) (before S a c z ξ G k g)) _).trans
    ((add_le_add hsum hn').trans ?_)
  change _ * (4 * seminorm T (r+1) (residual hp.measurable hf hk) + δ) + _ ≤ _
  linarith only [heq,mul_le_mul_of_nonneg_left hkn h0,mul_le_mul_of_nonneg_left hke h0]

end
end BLMS.Approx

namespace BLMS.Joining
open MeasureTheory Endpoint Weighted.HostKra

/-- The two-sided symbolic shift defines a measure-preserving action of
the integers extending the forward iterates. -/
theorem action_exists (μ : ProbabilityMeasure Symbolic)
    (hp : MeasurePreserving symbolicShift (μ : Measure Symbolic) μ) :
    ∃ T : Action (μ : Measure Symbolic), ∀ (n : ℕ) (x : Symbolic),
      T.op n x = symbolicShift^[n] x := by
  let op (m : ℤ) := (symbolicShift ^ m).toMeasurableEquiv
  have hnat (n : ℕ) (x : Symbolic) : op n x = symbolicShift^[n] x := by
    change (symbolicShift ^ (n : ℤ)) x = _
    rw [zpow_natCast]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',Homeomorph.mul_apply,ih,Function.iterate_succ_apply']
  have hpres (m : ℤ) : MeasurePreserving (op m) (μ : Measure Symbolic) μ := by
    have hpos (n : ℕ) : MeasurePreserving (op n) (μ : Measure Symbolic) μ := by
      rw [show ⇑(op n) = symbolicShift^[n] from funext (hnat n)]
      exact hp.iterate n
    obtain ⟨n,rfl | rfl⟩ := Int.eq_nat_or_neg m
    · exact hpos n
    · have heq : op (-(n:ℤ)) = (op n).symm := by
        unfold op
        rw [zpow_neg]
        rfl
      rw [heq]
      exact MeasurePreserving.symm _ (hpos n)
  refine ⟨⟨op,hpres,?_,?_⟩,hnat⟩
  · intro x
    change (symbolicShift ^ (0:ℤ)) x = x
    rw [zpow_zero]
    rfl
  · intro m n x
    change (symbolicShift ^ (m+n)) x = (symbolicShift ^ m) ((symbolicShift ^ n) x)
    rw [zpow_add,Homeomorph.mul_apply]

end BLMS.Joining

namespace BLMS.Joining
open MeasureTheory Endpoint
open scoped Classical ENNReal
noncomputable section

/-- The restriction of the anchor to F is dominated by a times the
reference law. Its Radon–Nikodym derivative therefore lies in L². -/
theorem density_anchor {J : ProbabilityMeasure Space} {μ : ProbabilityMeasure Symbolic}
    (hm : Marginals J μ) {a : ℕ} (ha : 0 < a) (S : Finset ℕ) (U : ℕ → Set Symbolic)
    (F : Set Symbolic) :
    ∃ w : Symbolic → ℝ, MemLp w 2 (μ : Measure Symbolic) ∧
      ∀ D : Set Symbolic, MeasurableSet D →
        (anchor J a S U).real (F ∩ D) =
          ∫ x, w x * D.indicator (fun _ => (1:ℝ)) x ∂(μ : Measure Symbolic) := by
  let ν := (anchor J a S U).restrict F
  let ρ := (a : ℝ≥0∞) • (μ : Measure Symbolic)
  have hν : ν ≤ ρ := by
    calc
      _ ≤ anchor J a S U := Measure.restrict_le_self
      _ ≤ (J : Measure Space).map (fun y => y a) :=
        Measure.map_mono Measure.restrict_le_self (measurable_pi_apply a)
      _ = (a : ℝ≥0∞) • (μ : Measure Symbolic).restrict (clock a) := hm a ha
      _ ≤ ρ := by
        rw [← Measure.restrict_smul]
        exact Measure.restrict_le_self
  have : IsFiniteMeasure ρ := by
    refine ⟨?_⟩
    simp [ρ]
  let w (x : Symbolic) := (a : ℝ) * (ν.rnDeriv ρ x).toReal
  have hbound : ν.rnDeriv ρ ≤ᵐ[(μ : Measure Symbolic)] 1 := by
    have h := Measure.rnDeriv_le_one_of_le hν
    rw [Filter.EventuallyLE,ae_iff] at h ⊢
    unfold ρ at h
    rw [smul_apply,smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)
  refine ⟨w,memLp_of_bounded (a:=0) (b:=(a:ℝ)) ?_ ?_ 2,?_⟩
  · filter_upwards [hbound] with x hx
    change ν.rnDeriv ρ x ≤ 1 at hx
    refine ⟨by unfold w; positivity,?_⟩
    exact mul_le_of_le_one_right (by positivity)
      ((ENNReal.toReal_mono ENNReal.one_ne_top hx).trans_eq ENNReal.toReal_one)
  · exact (measurable_const.mul (ν.measurable_rnDeriv ρ).ennreal_toReal).aestronglyMeasurable
  intro D hD
  have he : (fun x => w x * D.indicator (fun _ => (1:ℝ)) x) = D.indicator w := by
    ext x
    by_cases hx : x ∈ D <;> simp [hx]
  rw [he, integral_indicator hD]
  have hmass : ν.real D = (anchor J a S U).real (F ∩ D) := by
    simp only [measureReal_def,ν,Measure.restrict_apply hD,Set.inter_comm D F]
  rw [← hmass,← Measure.setIntegral_toReal_rnDeriv (Measure.absolutelyContinuous_of_le hν) D]
  unfold ρ w
  rw [Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_natCast,smul_eq_mul,
    integral_const_mul]

end
end BLMS.Joining


/-!
# Replacing the translated tests in the first average
-/
namespace BLMS.Joining
open Filter Finset MeasureTheory Topology Endpoint Weighted.HostKra
open scoped Classical
noncomputable section

def observation (E : Set Symbolic) (hE : IsClopen E) : Obs Symbolic :=
  ⟨E.indicator (fun _ => (1:ℝ)), measurable_const.indicator hE.isClosed.measurableSet,
    fun x => by simp only [Set.indicator]; split <;> simp⟩

def visiting (A : Set ℕ) (a : ℕ) (F : Set Symbolic) (n : ℕ) : ℝ :=
  if symbolicShift^[a*n] (symbolicOrbit A 0) ∈ F then 1 else 0

private lemma shifted_measurable (a : ℕ) (S : Finset ℕ) (U : ℕ → Set Symbolic)
    (hU : ∀ v, IsClopen (U v)) (n : ℕ) :
    MeasurableSet (shifted a S U n) := by
  rw [shifted,Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro v
  by_cases hv : v ∈ S
  · simp only [hv,true_implies]
    exact (hU v).isClosed.measurableSet.preimage (symbolicShift.continuous.iterate _).measurable
  · simp [hv]

private lemma indicator_shifted (a : ℕ) (S : Finset ℕ) (U : ℕ → Set Symbolic)
    (hU : ∀ v, IsClopen (U v)) (n : ℕ) (z : Symbolic) :
    (shifted a S U n).indicator (fun _ => (1:ℝ)) z =
    ∏ v ∈ S, observation (U v) (hU v) (symbolicShift^[(v-a)*n] z) := by
  by_cases hz : z ∈ shifted a S U n
  · rw [Set.indicator_of_mem hz]
    exact (prod_eq_one fun v hv => Set.indicator_of_mem (hz v hv) (fun _ => (1:ℝ))).symm
  · rw [Set.indicator_of_notMem hz]
    change ¬ ∀ v ∈ S, symbolicShift^[(v-a)*n] z ∈ U v at hz
    push Not at hz
    obtain ⟨v,hv,hout⟩ := hz
    exact (prod_eq_zero hv (Set.indicator_of_notMem hout (fun _ => (1:ℝ)))).symm

/-- Replace the translated indicators in the observed average by
functions whose differences have zero seminorm. -/
theorem replace_observed (A : Set ℕ) {J : ProbabilityMeasure Space}
    {μ : ProbabilityMeasure Symbolic} (hm : Marginals J μ)
    (hp : MeasurePreserving symbolicShift (μ : Measure Symbolic) μ)
    (a : ℕ) (ha : 0 < a) (S : Finset ℕ) (hS : ∀ v ∈ S, a < v)
    (U : ℕ → Set Symbolic) (hU : ∀ v, IsClopen (U v))
    (F : Set Symbolic) (l r : ℕ → ℕ)
    (hlen : Tendsto (fun N => r N - l N) atTop atTop) :
    ∃ (T : Action (μ : Measure Symbolic)) (w : Symbolic → ℝ),
      (∀ (n : ℕ) (x : Symbolic), T.op n x = symbolicShift^[n] x) ∧
      MemLp w 2 (μ : Measure Symbolic) ∧
      (∀ D : Set Symbolic, MeasurableSet D → (anchor J a S U).real (F ∩ D) =
        ∫ x, w x * D.indicator (fun _ => (1:ℝ)) x ∂(μ : Measure Symbolic)) ∧
      ∀ g : ℕ → Obs Symbolic,
        (∀ i ∈ S, seminorm T (S.card+1)
          (halfDiff (observation (U i) (hU i)) (g i)) = 0) →
        Tendsto (fun N => observed A J a S U F l r N -
          testedMean T l r S (fun i => ((i-a:ℕ):ℤ)) g (visiting A a F) w N)
          atTop (𝓝 0) := by
  obtain ⟨T,hT⟩ := action_exists μ hp
  obtain ⟨w,hw,hint⟩ := density_anchor hm ha S U F
  refine ⟨T,w,hT,hw,hint,?_⟩
  intro g hz
  let c := fun i : ℕ => ((i-a:ℕ):ℤ)
  let f := fun i => observation (U i) (hU i)
  have hc (i) (hi : i ∈ S) : c i ≠ 0 := by
    have := hS _ hi
    unfold c
    omega
  have hinj : Set.InjOn c S := by
    intro i hi j hj he
    have h1 := hS i hi
    have h2 := hS j hj
    unfold c at he
    omega
  have hb (n : ℕ) : |visiting A a F n| ≤ 1 := by unfold visiting; split <;> simp
  have h := weighted_replace_test T l r hlen S c hc hinj f g (visiting A a F) hb hz w hw
  have eq (N : ℕ) : observed A J a S U F l r N =
      testedMean T l r S c f (visiting A a F) w N := by
    unfold observed Realisation.mean testedMean
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [hint _ (shifted_measurable a S U hU n)]
    have he (i : ℕ) (z : Symbolic) :
        T.op (c i * n) z = symbolicShift^[(i-a)*n] z := by
      rw [← hT, Nat.cast_mul]
    simp only [indicator_shifted a S U hU,he,visiting,f]
    split <;> simp
  simp_rw [eq]
  exact h

end
end BLMS.Joining


/-!
# From a measurable factor to a product correlation

The anchor estimate, the factor identities and the orbit hypotheses
remain explicit. The proof below deduces the required comparison from
them without assuming a recurrence bound.
-/
namespace BLMS.Approx
open Filter Finset MeasureTheory Topology
open scoped Classical
noncomputable section

variable {Z : Type} [MeasurableSpace Z] [TopologicalSpace Z] [BorelSpace Z]
    [CompactSpace Z] [SecondCountableTopology Z] [TopologicalSpace.MetrizableSpace Z]
    {r : ℕ} {ν : Measure Z} [IsFiniteMeasure ν]
    {ξ : Measure (Fin (r+1) → Z)} [IsProbabilityMeasure ξ]
    {C : Fin (r+1) → ℕ} {S : Z → Z}
    {G : (Fin (r+1) → Z) → ℝ} {h : Z → ℝ} {g : Fin r → Z → ℝ}

theorem product_of_factor
    (hS : MeasurePreserving S ν ν) (hs : Continuous S) (hi : Function.Injective S)
    (hm : Marginals ξ ν C) (a : ℕ) (ha : 0 < a)
    (c : Fin r → ℕ) (hc : ∀ i, 0 < c i) (z : Z)
    (hu : ContinuousComparison.UniqueOnOrbit S a c z)
    (hξ : ∀ f : (Fin (r+1) → Z) → ℝ, Continuous f →
      Tendsto (fun J => (∑ j ∈ range J, f (ContinuousComparison.orbit S a c z j)) / (J:ℝ))
        atTop (𝓝 (∫ y, f y ∂ξ)))
    (hv : MeasurePreserving (step S (Fin.cons a (fun i => a+c i))) ξ ξ)
    (b : ℕ → ℝ) (hb : ∀ n, b n ∈ Set.Icc (0:ℝ) 1)
    (hh : UnitFun h) (hg : ∀ i, UnitFun (g i))
    (he : ∀ y, G y = h (y 0) * ∏ i, g i (y i.succ))
    (hp : 0 < ∫ y, G y ∂ξ)
    (l u : ℕ → ℕ) (hlen : Tendsto (fun N => u N - l N) atTop atTop)
    (ha' : Anchor ν ξ C S a c z b h l u)
    (D : ℕ → ℝ) (hD : Tendsto (fun N => D N - avg (l N) (u N) (weighted S c ξ G b g))
      atTop (𝓝 0)) : Joining.ProductModel l u D := by
  let p : Fin (r+1) → Z → ℝ := Fin.cons h g
  let v : Fin (r+1) → ℕ := Fin.cons a (fun i => a+c i)
  let w : Fin (r+1) → ℕ := Fin.cons a c
  have hp' : ∀ i, UnitFun (p i) := by
    intro i
    cases i using Fin.cases with
    | zero => simpa [p] using hh
    | succ i => simpa [p] using hg i
  have ep (y : Fin (r+1) → Z) : (∏ i, p i (y i)) = G y := by
    rw [Fin.prod_univ_succ,he]
    simp [p]
  have hG : UnitFun G := by
    rw [show G = fun y => ∏ i, p i (y i) from funext (fun y => (ep y).symm)]
    exact UnitFun.prod univ (u := fun i (y : Fin (r+1) → Z) => p i (y i)) (fun i =>
      (hp' i).comp (q := fun y : Fin (r+1) → Z => y i) (measurable_pi_apply i))
  have ht := comparison_of_continuous hS hm a c z b hb hG hh hg l u ha'
    (fun G' h' g' hG' hh' hg' =>
      ContinuousComparison.continuous_comparison hs hi a c z hu ξ hξ G' h' g' hG' hh' hg' l u hlen)
  refine ⟨Z,_,r+1,S,w,v,ξ,p,hs.measurable,?_,?_,inferInstance,hv,fun i => (hp' i).meas,
    fun i x => ((hp' i).bound x).1, fun i x => ((hp' i).bound x).2,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa [w] using ha
    | succ i => simpa [w] using hc i
  · intro i
    cases i using Fin.cases with
    | zero => simpa [v] using ha
    | succ i => simp [v, Nat.add_pos_left ha]
  · simp_rw [ep]
    exact hp
  have eq (n : ℕ) :
      (∫ y, (∏ i, p i (y i)) * (∏ i, p i ((step S w)^[n] y i)) ∂ξ) =
        after S a c ξ G h g n := by
    unfold after
    apply integral_congr_ae
    refine .of_forall fun y => ?_
    dsimp only
    rw [ep y,Fin.prod_univ_succ]
    simp only [step_iterate,p,w,Fin.cons_zero,Fin.cons_succ,mul_assoc]
  simp_rw [eq]
  simpa only [avg,sub_add_sub_cancel,add_zero] using hD.add ht

end
end BLMS.Approx

namespace BLMS.Approx
open Filter Finset MeasureTheory Topology Weighted.HostKra
open scoped Classical ENNReal
noncomputable section

variable {Z : Type} [MeasurableSpace Z] [TopologicalSpace Z] [BorelSpace Z]
    [CompactSpace Z] [SecondCountableTopology Z] [TopologicalSpace.MetrizableSpace Z]
    {r : ℕ} {ν : Measure Z} [IsProbabilityMeasure ν]
    {ξ : Measure (Fin (r+1) → Z)} [IsProbabilityMeasure ξ]
    {C : Fin (r+1) → ℕ} {S : Z → Z}
    {G : (Fin (r+1) → Z) → ℝ} {h : Z → ℝ} {g : Fin r → Z → ℝ}

theorem product_of_generic_factor
    (hS : MeasurePreserving S ν ν) (hs : Continuous S) (hi : Function.Injective S)
    (hm : Marginals ξ ν C) (a : ℕ) (ha : 0 < a)
    (c : Fin r → ℕ) (hc : ∀ i, 0 < c i) (z : Z)
    (hu : ContinuousComparison.UniqueOnOrbit S a c z)
    (hξ : ∀ f : (Fin (r+1) → Z) → ℝ, Continuous f →
      Tendsto (fun J => (∑ j ∈ range J, f (ContinuousComparison.orbit S a c z j)) / (J:ℝ))
        atTop (𝓝 (∫ y, f y ∂ξ)))
    (hv : MeasurePreserving (step S (Fin.cons a (fun i => a+c i))) ξ ξ)
    (hh : UnitFun h) (hg : ∀ i, UnitFun (g i))
    (he : ∀ y, G y = h (y 0) * ∏ i, g i (y i.succ))
    (hp : 0 < ∫ y, G y ∂ξ)
    (l u : ℕ → ℕ) (hlen : Tendsto (fun N => u N - l N) atTop atTop)
    {X : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (T : Action μ) (ht : ∀ n : ℕ, Continuous (T.op n))
    (U : Action ν) (hU : ∀ (n : ℕ) (y : Z), U.op n y = S^[n] y)
    (x : X) (hgen : ∀ d : X → ℝ, Continuous d → Tendsto (fun N =>
      (∑ n ∈ Ioc (l N) (u N), d (T.op n x)) / ((Ioc (l N) (u N)).card : ℝ))
        atTop (𝓝 (∫ y, d y ∂μ)))
    (p : X → Z) (hp' : Continuous p) (ho : ∀ n : ℕ, p (T.op n x) = S^[a*n] z)
    (hd : μ.map p ≤ (C 0:ℝ≥0∞) • ν) {f : X → ℝ}
    (hf : UnitFun f) (hfc : Continuous f)
    (hz : seminorm T (r+1) (residual hp'.measurable hf hh) = 0)
    (D : ℕ → ℝ) (hD : Tendsto (fun N => D N - avg (l N) (u N) (weighted S c ξ G (fun n : ℕ => f (T.op n x)) g))
      atTop (𝓝 0)) : Joining.ProductModel l u D := by
  have ha' := anchor_of_zero T ht U hU hS hs hm x l u hlen hgen a c z p hp' ho hd hf hfc hh hz
  exact product_of_factor hS hs hi hm a ha c hc z hu hξ hv _ (fun n => hf.bound (T.op n x))
    hh hg he hp l u hlen ha' D hD

end
end BLMS.Approx


namespace BLMS
open Filter MeasureTheory ProbabilityTheory Topology
open scoped Classical

namespace Dependence

/-! ## A two-colouring obstructing a fixed infinite B

The test uses y in B larger than every member of a finite E ⊆ B. This
choice makes the translates E + my pairwise disjoint for all m. Adapted
from the fixed-set argument in WeightedSumsets_Complete.lean. -/

private noncomputable def coin : Measure Bool :=
  Measure.uniformOfFinset Finset.univ

private instance coin_prob : IsProbabilityMeasure coin where
  measure_univ := by
    simp [coin, Measure.uniformOfFinset_apply, ENNReal.div_self]

private noncomputable def iid : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => coin)

private instance iid_prob : IsProbabilityMeasure iid := by
  unfold iid
  infer_instance

private theorem indep_coords :
    iIndepFun (fun i : ℕ => fun ω : ℕ → Bool => ω i) iid :=
  iIndepFun_infinitePi (P := fun _ : ℕ => coin)
    (X := fun _ : ℕ => id) (fun _ => measurable_id)

private def row (E : Finset ℕ) (y i : ℕ) (ω : ℕ → Bool) (x : E) : Bool :=
  ω (x.val + (1+i)*y)

private theorem rowMeas (E : Finset ℕ) (y i : ℕ) : Measurable (row E y i) :=
  Measurable.of_eval (fun _ => measurable_pi_apply _)

private theorem rowLaw (E : Finset ℕ) (y i : ℕ) :
    Measure.map (row E y i) iid = Measure.pi (fun _ : E => coin) := by
  let v (x : E) := x.val + (1+i)*y
  have hv : Function.Injective v :=
    fun _ _ h => Subtype.ext (Nat.add_right_cancel h)
  have h := (iIndepFun_iff_map_fun_eq_pi_map
    (fun (x : E) => (measurable_pi_apply (v x)).aemeasurable)).mp (indep_coords.precomp hv)
  simp only [iid, Measure.infinitePi_map_eval] at h
  exact h

private theorem rowIndep (E : Finset ℕ) (y : ℕ) (hy : ∀ x ∈ E, x < y)
    (i j : ℕ) (hij : i ≠ j) : IndepFun (row E y i) (row E y j) iid := by
  let S (n : ℕ) := E.image (fun x => x + (1+n)*y)
  have hdis : Disjoint (S i) (S j) := by
    rw [Finset.disjoint_left]
    intro z hi hj
    obtain ⟨x, hx, hxi⟩ := Finset.mem_image.mp hi
    obtain ⟨w, hw, hwj⟩ := Finset.mem_image.mp hj
    have hxy := hy x hx
    have hwy := hy w hw
    rcases lt_or_gt_of_ne hij with h | h
    · have hh := Nat.mul_le_mul_right y (show 1+i+1 ≤ 1+j by omega)
      rw [Nat.add_mul (1+i), one_mul] at hh
      omega
    · have hh := Nat.mul_le_mul_right y (show 1+j+1 ≤ 1+i by omega)
      rw [Nat.add_mul (1+j), one_mul] at hh
      omega
  let back (n : ℕ) (f : (S n) → Bool) (x : E) :=
    f ⟨x.val+(1+n)*y, Finset.mem_image_of_mem _ x.property⟩
  have mb (n : ℕ) : Measurable (back n) :=
    Measurable.of_eval (fun _ => measurable_pi_apply _)
  exact (indep_coords.indepFun_finset (S i) (S j) hdis (fun _ => measurable_pi_apply _)).comp
    (mb i) (mb j)

private noncomputable def hit (E : Finset ℕ) (c : Bool) : (E → Bool) → ℝ :=
  ({fun _ : E => c} : Set (E → Bool)).indicator 1

private theorem hitMeas (E : Finset ℕ) (c : Bool) : Measurable (hit E c) :=
  measurable_const.indicator (MeasurableSet.singleton _)

private theorem hitIntegrable (E : Finset ℕ) (c : Bool) (y i : ℕ) :
    Integrable (hit E c ∘ row E y i) iid := by
  have hm := (rowMeas E y i) (MeasurableSet.singleton (fun _ : E => c))
  exact (integrable_const (μ := iid) (1 : ℝ)).indicator hm

private theorem hitMean (E : Finset ℕ) (c : Bool) (y i : ℕ) :
    ∫ ω, hit E c (row E y i ω) ∂iid = (2⁻¹ : ℝ) ^ E.card := by
  rw [← integral_map (rowMeas E y i).aemeasurable (hitMeas E c).aestronglyMeasurable,
      rowLaw, hit, integral_indicator_one (MeasurableSet.singleton _), measureReal_def,
      Measure.pi_singleton]
  simp [coin, Measure.uniformOfFinset_apply_singleton]

private noncomputable def trials (E : Finset ℕ) (y i : ℕ) (ω : ℕ → Bool) : ℝ :=
  hit E false (row E y i ω) + hit E true (row E y i ω)

private theorem trialsLimit (E : Finset ℕ) (y : ℕ) (hy : ∀ x ∈ E, x < y) :
    ∀ᵐ ω ∂iid, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, trials E y i ω) / n)
        atTop (nhds (2 * (2⁻¹ : ℝ)^E.card)) := by
  let f : (E → Bool) → ℝ := fun v => hit E false v + hit E true v
  have hf : Measurable f := (hitMeas E false).add (hitMeas E true)
  have h0 := hitIntegrable E false y 0
  have h1 := hitIntegrable E true y 0
  have he : (∫ ω, trials E y 0 ω ∂iid) = 2 * (2⁻¹ : ℝ)^E.card := by
    rw [two_mul]
    exact (integral_add h0 h1).trans (congrArg₂ (· + ·) (hitMean E false y 0) (hitMean E true y 0))
  rw [← he]
  apply strong_law_ae_real (trials E y) (h0.add h1)
  · intro i j hij
    exact (rowIndep E y hy i j hij).comp hf hf
  · intro i
    have hid : IdentDistrib (row E y i) (row E y 0) iid iid :=
      ⟨(rowMeas E y i).aemeasurable, (rowMeas E y 0).aemeasurable,
        (rowLaw E y i).trans (rowLaw E y 0).symm⟩
    exact hid.comp hf

def ForFixedSet (ω : ℕ → Bool) (B : Set ℕ) (m : ℕ) : Prop :=
  ∃ c : Bool, ∀ x ∈ B, ∀ y ∈ B, ω (x + m * y) = c

noncomputable def fixedCount (ω : ℕ → Bool) (B : Set ℕ) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (ForFixedSet ω B)).card

private theorem fixedBound (ω : ℕ → Bool) (B : Set ℕ) (E : Finset ℕ)
    (hE : (E : Set ℕ) ⊆ B) (y : ℕ) (hy : y ∈ B) (N : ℕ) :
    (fixedCount ω B N : ℝ) ≤ ∑ i ∈ Finset.range N, trials E y i ω := by
  rw [fixedCount, ← Finset.sum_boole, show Finset.Icc 1 N = Finset.Ico 1 (N+1) by
    ext m
    simp, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine Finset.sum_le_sum fun i _ => ?_
  have hn (c : Bool) : 0 ≤ hit E c (row E y i ω) := by
    simp [hit, Set.indicator]
    split <;> norm_num
  unfold trials
  split
  · next hm =>
      obtain ⟨c, hc⟩ := hm
      have hrow : row E y i ω = fun _ : E => c :=
        funext (fun x => hc x (hE x.property) y hy)
      have he : hit E c (row E y i ω) = 1 := by simp [hrow, hit]
      cases c
      · exact le_add_of_le_of_nonneg he.ge (hn true)
      · exact le_add_of_nonneg_of_le (hn false) he.ge
  · exact add_nonneg (hn false) (hn true)

/-- One two-colouring defeats every fixed infinite B. The multiplier count
even allows the winning colour to depend on m. -/
theorem variable_colour :
    ∃ χ : ℕ → Bool, ∀ B : Set ℕ, B.Infinite →
      Tendsto (fun N : ℕ => (fixedCount χ B N : ℝ) / N) atTop (nhds 0) := by
  have global : ∀ᵐ ω ∂iid, ∀ (E : Finset ℕ) (y : ℕ), (∀ x ∈ E, x < y) →
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, trials E y i ω) / n)
        atTop (nhds (2 * (2⁻¹ : ℝ)^E.card)) := by
    refine ae_all_iff.mpr fun E => ae_all_iff.mpr fun y => ?_
    by_cases hy : ∀ x ∈ E, x < y
    · exact (trialsLimit E y hy).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hy h).elim
  obtain ⟨χ, hχ⟩ := global.exists
  refine ⟨χ, fun B hB => tendsto_order.mpr ⟨fun a ha =>
    Eventually.of_forall (fun _ => ha.trans_le (by positivity)), fun ε hε => ?_⟩⟩
  have hlim : Tendsto (fun n : ℕ => 2 * (2⁻¹ : ℝ)^n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)).const_mul (2 : ℝ)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  obtain ⟨E, hE, en⟩ := hB.exists_subset_card_eq n
  obtain ⟨y, hy, hsup⟩ := hB.exists_gt (E.sup id)
  have hy' : ∀ x ∈ E, x < y := fun _ hx => lt_of_le_of_lt (Finset.le_sup (f := id) hx) hsup
  have hsmall : 2 * (2⁻¹ : ℝ)^E.card < ε := by rw [en]; exact hn
  refine ((hχ E y hy').eventually (gt_mem_nhds hsmall)).mono fun N hN => ?_
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (fixedBound χ B E hE y hy N)
    (Nat.cast_nonneg N)) hN

end Dependence

/-- The infinite set in the multiplier theorem cannot be chosen independently
of the bound N. -/
theorem fixed_set_obstruction :
    ∃ χ : ℕ → Bool, ∀ B : Set ℕ, B.Infinite → (∀ x ∈ B, 0 < x) → ∀ c : Bool,
      Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter
        (fun m => ∀ x ∈ B, ∀ y ∈ B, χ (x+m*y) = c)).card : ℝ) / N) atTop (𝓝 0) := by
  obtain ⟨χ,hχ⟩ := Dependence.variable_colour
  refine ⟨χ, fun B hB _ c => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hχ B hB)
    (fun _ => by positivity) (fun N => ?_)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro m hm
  obtain ⟨hm',h⟩ := Finset.mem_filter.mp hm
  exact Finset.mem_filter.mpr ⟨hm',c,h⟩

end BLMS


namespace Weighted.HostKra
open Filter Finset MeasureTheory Topology
noncomputable section

/-- Ergodicity identifies the order-one Host–Kra power with the
square of the integral. The positive lags start with one. -/
theorem power_one_ergodic {X : Type*} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m]
    (S : Action m) (he : Ergodic (S.op 1) m) (f : Obs X) :
    power S 1 f = (∫ x, f x ∂m)^2 := by
  let H (K : ℕ) (x : X) := (∑ h ∈ Ioc 0 K, diff S h f x) / (K:ℝ)
  have hi (g : Obs X) : Integrable g.val m :=
    Integrable.of_bound g.meas.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact g.bound x)
  have hH (K : ℕ) : AEStronglyMeasurable (H K) m :=
    ((Finset.measurable_sum (Ioc 0 K) (fun i _ => (diff S i f).meas)).div_const (K:ℝ)).aestronglyMeasurable
  have hb (K : ℕ) : ∀ᵐ x ∂m, ‖H K x‖ ≤ 1 := by
    apply ae_of_all
    intro x
    unfold H
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) K)]
    refine div_le_one_of_le₀ ((abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
    simpa [Nat.card_Ioc] using sum_le_card_nsmul (Ioc 0 K) (fun h => |diff S h f x|) 1
      (fun h _ => (diff S h f).bound x)
  have hit (n : ℕ) (x : X) : (S.op 1)^[n] x = S.op n x := by
    induction n with
    | zero => simp [S.zero]
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih, ← S.add,Nat.cast_succ,add_comm]
  have hpt := BLMS.Generic.pointwise he (shift S 1 f).meas (hi _)
  have heq : (∫ x, shift S 1 f x ∂m) = ∫ x, f x ∂m := (S.preserve 1).integral_comp' f.val
  rw [heq] at hpt
  have hlim : ∀ᵐ x ∂m, Tendsto (fun K => H K x) atTop (𝓝 (f x * ∫ y, f y ∂m)) := by
    filter_upwards [hpt] with x hx
    refine (hx.const_mul (f x)).congr fun K => ?_
    unfold H birkhoffSum
    rw [← mul_div_assoc,mul_sum,show Ioc 0 K = Ico 1 (K+1) by ext; simp; omega,
      sum_Ico_eq_sum_range,Nat.add_sub_cancel]
    congr 1
    apply sum_congr rfl
    intro i _
    change f x * f (S.op 1 ((S.op 1)^[i] x)) = f x * f (S.op (↑(1+i : ℕ)) x)
    rw [hit,← S.add,Nat.cast_add,Nat.cast_one]
  have hint := tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    hH (integrable_const _) hb hlim
  rw [integral_mul_const, ← pow_two] at hint
  rw [power]
  apply Tendsto.limUnder_eq
  refine hint.congr fun K => ?_
  unfold H
  rw [integral_div,integral_finsetSum (Ioc 0 K) (fun h _ => hi (diff S h f))]
  rfl

end
end Weighted.HostKra


namespace BLMS.Joining
open MeasureTheory Filter Topology Endpoint
open scoped Classical ENNReal
noncomputable section

/-- The map induced on a cyclic component of period a is the a-th
iterate. Ergodicity passes to the normalized restriction. -/
theorem ergodic_on_cycle {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X → X} (he : Ergodic T μ) {a : ℕ} (ha : 0 < a) {C : Set X}
    (hC : MeasurableSet C) (hp : T^[a] ⁻¹' C =ᵐ[μ] C)
    (hd : ∀ᵐ x ∂μ, x ∈ C → ∀ j : ℕ, j < a → T^[j] x ∈ C → j = 0) :
    Ergodic T^[a] ((a:ℝ≥0∞) • μ.restrict C) := by
  have hm := (he.toMeasurePreserving.iterate a).restrict_preimage hC
  rw [Measure.restrict_congr_set hp] at hm
  refine Ergodic.of_preimage_eq (hm.smul_measure _) ?_
  intro s hs hs'
  let F := s ∩ C
  let E := ⋃ j : Fin a, T^[j.val] ⁻¹' F
  have hE : MeasurableSet E := MeasurableSet.iUnion fun j =>
    (hs.inter hC).preimage (he.measurable.iterate _)
  have mem (x : X) : x ∈ E ↔ ∃ j : Fin a, T^[j.val] x ∈ F := Set.mem_iUnion
  have hper : T^[a] ⁻¹' F =ᵐ[μ] F := by
    filter_upwards [hp] with x hx
    have hy : T^[a] x ∈ s ↔ x ∈ s := Set.ext_iff.mp hs' x
    exact and_congr hy hx
  have inv : T ⁻¹' E =ᵐ[μ] E := by
    filter_upwards [hper] with x hx
    change T^[a] x ∈ F ↔ x ∈ F at hx
    change T x ∈ E ↔ x ∈ E
    rw [mem,mem]
    constructor
    · rintro ⟨⟨j,hj⟩,h⟩
      change T^[j] (T x) ∈ F at h
      rw [← Function.iterate_succ_apply] at h
      by_cases hj' : j+1 < a
      · exact ⟨⟨j+1,hj'⟩,h⟩
      rw [show j.succ = a by omega] at h
      exact ⟨⟨0,ha⟩,hx.mp h⟩
    · rintro ⟨⟨j,hj⟩,h⟩
      cases j with
      | zero =>
        refine ⟨⟨a-1,by omega⟩,?_⟩
        change T^[a-1] (T x) ∈ F
        rw [← Function.iterate_succ_apply,show (a-1).succ = a by omega]
        exact hx.mpr h
      | succ j => exact ⟨⟨j,by omega⟩,h⟩
  have heq : E =ᵐ[μ.restrict C] s := by
    refine (ae_restrict_iff' hC).mpr ?_
    filter_upwards [hd] with x hx
    intro hxc
    rw [mem]
    constructor
    · rintro ⟨j,hj⟩
      rw [hx hxc j.val j.isLt hj.2] at hj
      exact hj.1
    · exact fun h => ⟨⟨0,ha⟩,h,hxc⟩
  have hmain := he.toPreErgodic.aeconst_set hE.nullMeasurableSet inv
  rw [eventuallyEmptyOrUniv_iff] at hmain ⊢
  rcases hmain with h | h
  · left
    apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_of_ae h,heq] with x hx hx'
    exact hx'.mp hx
  · right
    apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_of_ae h,heq] with x hx hx'
    exact fun h => hx (hx'.mpr h)

/-- On a symbolic orbit, clock a has period a and its first positive
return time is a. Both properties pass to the orbit closure. -/
theorem clock_ergodic {A : Set ℕ} {μ : ProbabilityMeasure Symbolic}
    (he : Ergodic symbolicShift (μ : Measure Symbolic))
    (hs : ∀ᵐ z ∂(μ : Measure Symbolic), ∀ k : ℕ,
      z ∈ closure (Set.range fun n => symbolicOrbit A (n+k)))
    {a : ℕ} (ha : 0 < a) :
    Ergodic symbolicShift^[a] ((a:ℝ≥0∞) • (μ : Measure Symbolic).restrict (clock a)) := by
  have hc := clock_clopen a
  have hi (j : ℕ) := hc.preimage (symbolicShift.continuous.iterate j)
  have hcl : ∀ᵐ z ∂(μ : Measure Symbolic), z ∈ closure (Set.range (symbolicOrbit A)) :=
    hs.mono fun _ hz => hz 0
  refine ergodic_on_cycle he ha hc.isClosed.measurableSet ?_ ?_
  · filter_upwards [hcl] with z hz
    let D := (clock a ∩ symbolicShift^[a] ⁻¹' clock a) ∪
      ((clock a)ᶜ ∩ (symbolicShift^[a] ⁻¹' clock a)ᶜ)
    have hd : IsClosed D := (hc.isClosed.inter (hi a).isClosed).union
      (hc.isOpen.isClosed_compl.inter (hi a).isOpen.isClosed_compl)
    have hin : Set.range (symbolicOrbit A) ⊆ D := by
      rintro _ ⟨n,rfl⟩
      simp only [D,Set.mem_union,Set.mem_inter_iff,Set.mem_preimage,Set.mem_compl_iff,
        orbit_iterate,orbit_clock A ha,Nat.dvd_add_left (dvd_refl a)]
      tauto
    have h := closure_minimal hin hd hz
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact iff_of_true h₂ h₁
    · exact iff_of_false h₂ h₁
  · filter_upwards [hcl] with z hz
    intro h j hj hj'
    by_contra hne
    let D := (clock a ∩ symbolicShift^[j] ⁻¹' clock a)ᶜ
    have hd : IsClosed D := (hc.isOpen.inter (hi j).isOpen).isClosed_compl
    have hin : Set.range (symbolicOrbit A) ⊆ D := by
      rintro _ ⟨n,rfl⟩
      simp only [D,Set.mem_compl_iff,Set.mem_inter_iff,Set.mem_preimage,orbit_iterate,orbit_clock A ha]
      rintro ⟨hn,hn'⟩
      exact hne (Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_right hn).mp hn') hj)
    exact closure_minimal hin hd hz ⟨h,hj'⟩

end
end BLMS.Joining

namespace Weighted.HostKra
open MeasureTheory Finset Filter
open scoped ENNReal InnerProductSpace Topology
noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ m : Measure X}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure m]

namespace Tensor

/-- A bounded density allows integration against m to be represented by a
single bounded test observable for μ, at the cost of the factor a. -/
private lemma test (a : ℕ) (ha : 0 < a) (hdom : m ≤ (a:ℝ≥0∞) • μ) (f : Obs X) :
    ∃ g : Obs X, ∀ h : Obs X, (∫ x, f x * h x ∂m) =
      (a:ℝ) * ⟪vec μ g, vec μ h⟫_ℝ := by
  let ρ := (a : ℝ≥0∞) • μ
  have : IsFiniteMeasure ρ := by
    refine ⟨?_⟩
    simp [ρ]
  let w := fun x => (m.rnDeriv ρ x).toReal
  have hw : Measurable w := (m.measurable_rnDeriv ρ).ennreal_toReal
  have hbound : m.rnDeriv ρ ≤ᵐ[μ] 1 := by
    have h := Measure.rnDeriv_le_one_of_le (show m ≤ ρ from hdom)
    rw [Filter.EventuallyLE,ae_iff] at h ⊢
    unfold ρ at h
    rw [smul_apply,smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)
  let g : Obs X := ⟨fun x => min (w x) 1 * f x, (hw.min measurable_const).mul f.meas,
    fun x => by
      rw [abs_mul,abs_of_nonneg (by unfold w; positivity : 0 ≤ min (w x) 1)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (min_le_right _ _)).trans (f.bound x)⟩
  refine ⟨g, fun h => ?_⟩
  have hmw : m ≪ ρ := Measure.absolutelyContinuous_of_le hdom
  rw [vec_inner, ← integral_rnDeriv_smul hmw]
  change (∫ x, w x • (f x * h x) ∂((a:ℝ≥0∞) • μ)) = _
  rw [integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [hbound] with x hx
  have hle : w x ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top (show m.rnDeriv ρ x ≤ 1 from hx)).trans_eq
      ENNReal.toReal_one
  change w x * (f x * h x) = min (w x) 1 * f x * h x
  rw [min_eq_left hle, mul_assoc]

private def square (g : Obs X) : Obs (X × X) :=
  ⟨fun z => g z.1 * g z.2, (g.meas.comp measurable_fst).mul (g.meas.comp measurable_snd),
    fun z => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (g.bound _)).trans (g.bound _)⟩

private lemma square_inner (g h : Obs X) :
    ⟪vec (μ.prod μ) (square g), vec (μ.prod μ) (square h)⟫_ℝ =
      ⟪vec μ g, vec μ h⟫_ℝ ^ 2 := by
  rw [vec_inner,vec_inner,sq,← integral_prod_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  change g z.1 * g z.2 * (h z.1 * h z.2) = g z.1 * h z.1 * (g z.2 * h z.2)
  ring

private def orbit (T : Action μ) (a : ℕ) (f : Obs X) (n : ℤ) :=
  vec (μ.prod μ) (square (shift T (a*n) f))

private lemma lag_bound (T : Action μ) (a : ℕ) (f : Obs X) (n : ℤ) (h : ℕ) :
    |⟪orbit T a f (n+h), orbit T a f n⟫_ℝ| ≤ power T 1 (diff T (a*h) f) := by
  unfold orbit
  rw [square_inner, real_inner_comm, abs_of_nonneg (sq_nonneg _)]
  have he : ⟪vec μ (shift T (a*n) f), vec μ (shift T (a*(n+h)) f)⟫_ℝ =
      ∫ x, diff T (a*h) f x ∂μ := by
    rw [vec_inner,← (T.preserve (a*n)).integral_comp' (diff T (a*h) f).val]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    change f (T.op (a*n) x) * f (T.op (a*(n+h)) x) =
      f (T.op (a*n) x) * f (T.op (a*h) (T.op (a*n) x))
    rw [← T.add,mul_add,add_comm]
  rw [he]
  exact power_one_ge T _

private lemma lag_average (T : Action μ) (a : ℕ) (ha : 0 < a) (f : Obs X)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, (∑ h ∈ Ioc 0 K, power T 1 (diff T (a*h) f)) / K ≤
      (a:ℝ)*power T 2 f + ε := by
  let F := fun h : ℕ => power T 1 (diff T h f)
  have ht : Tendsto (fun K : ℕ => (a:ℝ)*((∑ h ∈ Ioc 0 (a*K), F h) / ((a*K:ℕ):ℝ)))
      atTop (𝓝 ((a:ℝ)*power T 2 f)) :=
    ((power_rec T 1 f).comp
      (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n ha) tendsto_id)).const_mul _
  filter_upwards [ht.eventually_lt_const (lt_add_of_pos_right _ hε),
    eventually_gt_atTop (0:ℕ)] with K hK hk
  refine le_trans ?_ hK.le
  rw [Nat.cast_mul,show (a:ℝ) * ((∑ h ∈ Ioc 0 (a*K), F h) / ((a:ℝ)*K)) =
    (∑ h ∈ Ioc 0 (a*K), F h) / K by field_simp]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine sum_le_sum_of_injOn (fun h => a*h) ?_ ?_ ?_ ?_
  · exact (show Function.Injective (fun h => a*h) from
      fun _ _ he => Nat.mul_left_cancel ha he).injOn
  · intro n hn
    obtain ⟨h, hh, rfl⟩ := mem_image.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hh
    exact mem_Ioc.mpr ⟨Nat.mul_pos ha h₁, Nat.mul_le_mul_left _ h₂⟩
  · intro h _
    simp [F]
  · exact fun _ _ _ => power_nonneg T 0 _

private lemma mean_bound (T : Action μ) (a : ℕ) (ha : 0 < a) (f : Obs X) (ε : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ‖∑ n ∈ Ioc 0 N, orbit T a f n‖ / (N:ℝ) ≤
      Real.sqrt (2 * ((a:ℝ) * power T 2 f)) + ε := by
  let D (N : ℕ) := Ico (1:ℤ) ((N:ℤ)+1)
  have hcard (N : ℕ) : (D N).card = N := by simp [D,Int.card_Ico]
  have hlen : Tendsto (fun N => (D N).card) atTop atTop := by
    simp only [hcard]
    exact tendsto_id
  have hc (h : ℕ) (_ : 0 < h) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ N : ℕ in atTop,
        |∑ n ∈ D N, ⟪orbit T a f (n+h), orbit T a f n⟫_ℝ| / ((D N).card:ℝ) ≤
          power T 1 (diff T (a*h) f) + δ := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    rw [hcard]
    refine le_trans ?_ (le_add_of_nonneg_right hδ.le)
    rw [div_le_iff₀ (by positivity)]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (s := D N) (fun n _ => lag_bound T a f n h)).trans_eq ?_
    rw [sum_const,hcard,nsmul_eq_mul,mul_comm]
  have hpos : 0 ≤ (a:ℝ) * power T 2 f :=
    mul_nonneg (Nat.cast_nonneg _) (power_nonneg T 1 _)
  have hv := van_der_corput (orbit T a f) (fun _ => vec_bound _)
    (fun _ => 1) (fun N => (N:ℤ)+1) hlen
    (fun h => power T 1 (diff T (a*h) f)) hc _ hpos (lag_average T a ha f) ε hε
  filter_upwards [hv] with N hN
  have he : ∑ n ∈ Ioc 0 N, orbit T a f n = ∑ n ∈ D N, orbit T a f n := by
    refine sum_bij (fun n _ => (n:ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro n hn
      rw [mem_Ioc] at hn
      unfold D
      rw [mem_Ico]
      omega
    · intros
      omega
    · intro n hn
      change n ∈ Ico (1:ℤ) (N+1) at hn
      rw [mem_Ico] at hn
      refine ⟨n.toNat,mem_Ioc.mpr ?_,?_⟩ <;> omega
  rw [he]
  change ‖∑ n ∈ D N, orbit T a f n‖ / ((D N).card:ℝ) ≤ _ at hN
  rwa [hcard] at hN

end Tensor

open Tensor

/-- The tensor of two translates has the square of the original inner
product. A change of measure in each coordinate costs a factor of a. -/
theorem tensor_bound (T : Action μ) (S : Action m) (a : ℕ) (ha : 0 < a)
    (hop : ∀ (n : ℕ) (x : X), S.op n x = T.op ((a:ℤ)*n) x)
    (hdom : m ≤ (a:ℝ≥0∞) • μ) (f : Obs X) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Ioc 0 N, (∫ x, f x * f (S.op n x) ∂m)^2) / (N:ℝ) ≤
        (a:ℝ)^2 * Real.sqrt (2 * ((a:ℝ) * power T 2 f)) + ε := by
  obtain ⟨g,hg⟩ := test a ha hdom f
  let w := vec (μ.prod μ) (Tensor.square g)
  have hw : ‖w‖ ≤ 1 := vec_bound _
  have term (n : ℕ) : (∫ x, f x * f (S.op n x) ∂m)^2 =
      (a:ℝ)^2 * ⟪w, orbit T a f n⟫_ℝ := by
    simp_rw [hop]
    change (∫ x, f x * shift T ((a:ℤ)*n) f x ∂m)^2 = _
    rw [hg,mul_pow]
    exact congrArg ((a:ℝ)^2 * ·) (square_inner g (shift T ((a:ℤ)*n) f)).symm
  filter_upwards [mean_bound T a ha f (ε / (a:ℝ)^2) (by positivity)] with N hN
  simp_rw [term]
  rw [← mul_sum, ← inner_sum, mul_div_assoc]
  have hi : ⟪w, ∑ n ∈ Ioc 0 N, orbit T a f n⟫_ℝ ≤ ‖∑ n ∈ Ioc 0 N, orbit T a f n‖ :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hw))
  refine (mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right hi (Nat.cast_nonneg N)).trans hN) (sq_nonneg (a:ℝ))).trans_eq ?_
  rw [mul_add,mul_div_cancel₀ _ (by positivity : (a:ℝ)^2 ≠ 0)]

theorem power_two_transfer (T : Action μ) (S : Action m) (a : ℕ) (ha : 0 < a)
    (hop : ∀ (n : ℕ) (x : X), S.op n x = T.op ((a:ℤ)*n) x)
    (hdom : m ≤ (a:ℝ≥0∞) • μ)
    (hone : ∀ f : Obs X, power S 1 f = (∫ x, f x ∂m)^2) (f : Obs X) :
    power S 2 f ≤ 4 * (a:ℝ)^3 * Real.sqrt (power T 2 f) := by
  have ht := power_rec S 1 f
  simp_rw [hone] at ht
  have h : power S 2 f ≤ (a:ℝ)^2 * Real.sqrt (2 * ((a:ℝ) * power T 2 f)) := by
    refine le_of_forall_pos_le_add fun ε hε => le_of_tendsto ht ?_
    exact tensor_bound T S a ha hop hdom f ε hε
  refine h.trans ?_
  have hp : 0 ≤ power T 2 f := power_nonneg T 1 _
  have hge : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  rw [show 4 * (a:ℝ)^3 * Real.sqrt (power T 2 f) =
    (a:ℝ)^2 * (4*a * Real.sqrt (power T 2 f)) by ring]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt hp,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) hp

theorem tensor_base (T : Action μ) (S : Action m) (a : ℕ) (ha : 0 < a)
    (hop : ∀ (n : ℕ) (x : X), S.op n x = T.op ((a:ℤ)*n) x)
    (hdom : m ≤ (a:ℝ≥0∞) • μ) (f : Obs X) (hf : seminorm T 2 f = 0) :
    Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, (∫ x, f x * f (S.op n x) ∂m)^2) / (N:ℝ))
      atTop (𝓝 0) := by
  have hp : power T 2 f = 0 := by
    rw [← seminorm_pow T 2 (by decide) f,hf,zero_pow (by decide : (2:ℕ)^2 ≠ 0)]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [tensor_bound T S a ha hop hdom f (ε/2) (half_pos hε)] with N hN
  simp only [hp,mul_zero,Real.sqrt_zero,zero_add] at hN
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact hN.trans_lt (half_lt_self hε)

end
end Weighted.HostKra

/-!
# Passing seminorm nullity to a component of a power

The square bound at order two propagates to all higher orders.
Each induction step costs a single factor a, since the positive
multiples of a form part of the full set of positive lags.
-/

namespace Weighted.HostKra
open Filter Finset MeasureTheory Topology
open scoped ENNReal
noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ m : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure m] (T : Action μ) (S : Action m)


private theorem square_mean_le {K : ℕ} (hK : 0 < K) (f : ℕ → ℝ) :
    ((∑ h ∈ Ioc 0 K, f h) / K)^2 ≤ (∑ h ∈ Ioc 0 K, f h ^ 2) / K := by
  have hk : 0 < (K:ℝ) := by positivity
  have h := sum_mul_sq_le_sq_mul_sq (Ioc 0 K) (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,mul_one] at h
  rw [div_pow]
  apply (div_le_div_iff₀ (by positivity) hk).mpr
  exact (mul_le_mul_of_nonneg_right h hk.le).trans_eq (by ring)

private theorem pos_power {k : ℕ} (hk : 0 < k) (f : Obs X) : 0 ≤ power T k f := by
  cases k with
  | zero => omega
  | succ k => exact power_nonneg T k f

/-- Jensen's inequality followed by inclusion of the sampled lags
in the full interval. -/
theorem power_step (a : ℕ) (ha : 0 < a)
    (hop : ∀ (n : ℕ) (x : X), S.op n x = T.op ((a:ℤ)*n) x)
    {k : ℕ} (hk : 0 < k) {D : ℝ} (hD : 0 ≤ D)
    (ih : ∀ f : Obs X, (power S k f)^2 ≤ D * power T k f) (f : Obs X) :
    (power S (k+1) f)^2 ≤ (D*a) * power T (k+1) f := by
  have hm : Tendsto (fun K : ℕ => a*K) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n ha) tendsto_id
  apply le_of_tendsto_of_tendsto ((power_rec S k f).pow 2)
    (((power_rec T k f).comp hm).const_mul (D*a))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with K hK
  let u (j : ℕ) := power T k (diff T j f)
  have hu (j : ℕ) : 0 ≤ u j := pos_power T hk _
  have inj : Function.Injective (fun j : ℕ => a*j) :=
    fun _ _ => Nat.mul_left_cancel ha
  have hsum : (∑ h ∈ Ioc 0 K, u (a*h)) ≤ ∑ h ∈ Ioc 0 (a*K), u h := by
    rw [← sum_image (f:=u) inj.injOn]
    apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hu j)
    intro j hj
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hj
    obtain ⟨hp,hl⟩ := mem_Ioc.mp hh
    exact mem_Ioc.mpr ⟨Nat.mul_pos ha hp,Nat.mul_le_mul_left a hl⟩
  have he (h : ℕ) : diff S h f = diff T (↑(a*h:ℕ)) f := by
    simp only [diff,Nat.cast_mul,hop]
  have hi : (∑ h ∈ Ioc 0 K, (power S k (diff S h f))^2) ≤
      D * ∑ h ∈ Ioc 0 (a*K), u h := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hsum hD)
    rw [mul_sum]
    apply sum_le_sum
    intro h _
    exact (ih _).trans_eq (by rw [he])
  refine (square_mean_le hK (fun h => power S k (diff S h f))).trans ?_
  refine (div_le_div_of_nonneg_right hi (Nat.cast_nonneg _)).trans_eq ?_
  change _ = D * a * ((∑ h ∈ Ioc 0 (a*K), u h) / (↑(a*K:ℕ):ℝ))
  rw [Nat.cast_mul]
  field_simp

/-- A quantitative change of reference measure and step. -/
theorem power_transfer (a : ℕ) (ha : 0 < a)
    (hop : ∀ (n : ℕ) (x : X), S.op n x = T.op ((a:ℤ)*n) x)
    (hdom : m ≤ (a:ℝ≥0∞) • μ)
    (hone : ∀ f : Obs X, power S 1 f = (∫ x, f x ∂m)^2)
    {k : ℕ} (hk : 2 ≤ k) (f : Obs X) :
    (power S k f)^2 ≤ (4 * (a:ℝ)^3)^2 * (a:ℝ)^(k-2) * power T k f := by
  induction k, hk using Nat.le_induction generalizing f with
  | base =>
    have h := power_two_transfer T S a ha hop hdom hone f
    have h' := pow_le_pow_left₀ (power_nonneg S 1 f) h 2
    rw [mul_pow, Real.sq_sqrt (power_nonneg T 1 f)] at h'
    simpa only [Nat.sub_self, pow_zero,mul_one] using h'
  | succ k hk ih =>
    have h := power_step T S a ha hop (by omega : 0 < k) (by positivity) ih f
    rw [show k+1-2 = k-2+1 by omega, pow_succ (a:ℝ) (k-2), ← mul_assoc]
    exact h

theorem seminorm_null_of_one (a : ℕ) (ha : 0 < a)
    (hop : ∀ (n : ℕ) (x : X), S.op n x = T.op ((a:ℤ)*n) x)
    (hdom : m ≤ (a:ℝ≥0∞) • μ)
    (hone : ∀ f : Obs X, power S 1 f = (∫ x, f x ∂m)^2)
    {k : ℕ} (hk : 2 ≤ k) (f : Obs X) (hz : seminorm T k f = 0) :
    seminorm S k f = 0 := by
  have hk' : 0 < k := by omega
  have h := power_transfer T S a ha hop hdom hone hk f
  rw [← seminorm_pow T k hk', hz, zero_pow (by positivity), mul_zero] at h
  have he := sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))
  exact eq_zero_of_pow_eq_zero ((seminorm_pow S k hk' f).trans he)

/-- A seminorm-null observable stays null on an ergodic component of
the power, for every order at least two. -/
theorem seminorm_null_transfer (a : ℕ) (ha : 0 < a)
    (hop : ∀ (n : ℕ) (x : X), S.op n x = T.op ((a:ℤ)*n) x)
    (hdom : m ≤ (a:ℝ≥0∞) • μ) (he : Ergodic (S.op 1) m)
    {k : ℕ} (hk : 2 ≤ k) (f : Obs X) (hz : seminorm T k f = 0) :
    seminorm S k f = 0 :=
  seminorm_null_of_one T S a ha hop hdom (power_one_ergodic S he) hk f hz

end
end Weighted.HostKra

namespace Weighted.HostKra
open Filter MeasureTheory Finset Topology
noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] (T : Action μ)

/-- Homogeneity of the recursively defined powers, provided both
observables are bounded by one. -/
theorem power_smul (k : ℕ) (f g : Obs X) (c : ℝ) (h : ∀ x, g x = c * f x) :
    power T k g = c^(2^k) * power T k f := by
  induction k generalizing f g c with
  | zero =>
    simp only [power_zero,h,pow_zero,pow_one,integral_const_mul]
  | succ k ih =>
    apply tendsto_nhds_unique (power_rec T k g)
    refine ((power_rec T k f).const_mul (c^(2^(k+1):ℕ))).congr' ?_
    filter_upwards with K
    rw [← mul_div_assoc,mul_sum]
    apply congrArg (· / (K : ℝ))
    apply sum_congr rfl
    intro n _
    have hd (x : X) : diff T n g x = c^2 * diff T n f x := by
      simp only [diff,h]
      ring
    rw [ih _ _ _ hd,← pow_mul, pow_succ 2 k, Nat.mul_comm 2]

/-- Multiplying by a scalar preserves the vanishing of any order
of the seminorm. -/
theorem seminorm_null_smul (k : ℕ) (f g : Obs X) (c : ℝ) (h : ∀ x, g x = c * f x)
    (hz : seminorm T k f = 0) : seminorm T k g = 0 := by
  have hf : power T k f = 0 := by
    cases k with
    | zero => simpa [seminorm] using hz
    | succ k =>
      rw [← seminorm_pow T (k+1) (by omega), hz, zero_pow (by positivity)]
  rw [seminorm,power_smul T k f g c h,hf,mul_zero,abs_zero,
    Real.zero_rpow (by positivity)]

end
end Weighted.HostKra

/-!
# Seminorms under a measure-preserving factor map

Only the nonnegative powers need to commute almost everywhere. The
exceptional set may depend on the power.
-/

namespace Weighted.HostKra
open Filter MeasureTheory Finset Topology
noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {m : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure m]
  (T : Action μ) (S : Action m) (p : X → Y)

theorem power_map (hp : MeasurePreserving p μ m)
    (hcomm : ∀ n : ℕ, ∀ᵐ x ∂μ, p (T.op n x) = S.op n (p x))
    (k : ℕ) (f : Obs X) (g : Obs Y) (hf : ∀ᵐ x ∂μ, f x = g (p x)) :
    power T k f = power S k g := by
  induction k generalizing f g with
  | zero =>
    rw [power_zero,power_zero,← hp.map_eq,
      integral_map hp.measurable.aemeasurable g.meas.aestronglyMeasurable]
    exact integral_congr_ae hf
  | succ k ih =>
    apply tendsto_nhds_unique (power_rec T k f)
    refine (power_rec S k g).congr' (.of_forall fun K => ?_)
    refine congrArg (· / (K:ℝ)) (sum_congr rfl fun h _ => Eq.symm (ih _ _ ?_))
    filter_upwards [hf,(T.preserve h).quasiMeasurePreserving.ae hf,hcomm h] with x hx hx' hc
    change f x * f (T.op h x) = g (p x) * g (S.op h (p x))
    rw [hx,hx',hc]

theorem seminorm_map (hp : MeasurePreserving p μ m)
    (hcomm : ∀ n : ℕ, ∀ᵐ x ∂μ, p (T.op n x) = S.op n (p x))
    (k : ℕ) (f : Obs X) (g : Obs Y) (hf : ∀ᵐ x ∂μ, f x = g (p x)) :
    seminorm T k f = seminorm S k g := by
  rw [seminorm,seminorm,power_map T S p hp hcomm k f g hf]

end
end Weighted.HostKra

namespace BLMS

open MeasureTheory ProbabilityTheory MeasurableSpace
open scoped ENNReal
noncomputable section

variable {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]

private def finiteBoxes (X : Type*) [MeasurableSpace X] : Set (Set (ℕ → X)) :=
  {A | ∃ (s : Finset ℕ) (E : ℕ → Set X), (∀ i ∈ s, MeasurableSet (E i)) ∧
    A = {y : ℕ → X | ∀ i ∈ s, y i ∈ E i}}

private lemma boxes_generate :
    (inferInstance : MeasurableSpace (ℕ → X)) = generateFrom (finiteBoxes X) := by
  apply le_antisymm
  · rw [show (inferInstance : MeasurableSpace (ℕ → X)) = _ from
      pi_eq_generateFrom_projections (α := fun _ : ℕ => X)]
    apply generateFrom_mono
    rintro A ⟨i, B, hB, rfl⟩
    refine ⟨{i}, fun _ => B, fun _ _ => hB, ?_⟩
    ext y
    simp [Function.eval]
  · apply generateFrom_le
    rintro A ⟨s, E, hE, rfl⟩
    exact MeasurableSet.pi s.countable_toSet hE

private lemma boxes_inter : IsPiSystem (finiteBoxes X) := by
  rintro A ⟨s,E,hE,rfl⟩ B ⟨t,D,hD,rfl⟩ _
  refine ⟨s ∪ t, fun i => (if i ∈ s then E i else Set.univ) ∩
      (if i ∈ t then D i else Set.univ), ?_, ?_⟩
  · intro i _
    apply MeasurableSet.inter
    · split
      · exact hE i ‹i ∈ s›
      · exact MeasurableSet.univ
    · split
      · exact hD i ‹i ∈ t›
      · exact MeasurableSet.univ
  · ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union]
    constructor
    · rintro ⟨h,k⟩ i _
      constructor
      · split
        · exact h i ‹i ∈ s›
        · exact Set.mem_univ _
      · split
        · exact k i ‹i ∈ t›
        · exact Set.mem_univ _
    · intro h
      constructor
      · intro i hi
        simpa only [ite_eq_left hi] using (h i (Or.inl hi)).1
      · intro i hi
        simpa only [ite_eq_left hi] using (h i (Or.inr hi)).2

variable (K : Kernel Z X) [IsMarkovKernel K]

omit [IsMarkovKernel K] in
private lemma kernel_box_measurable (s : Finset ℕ) (E : ℕ → Set X)
    (hE : ∀ i ∈ s, MeasurableSet (E i)) :
    Measurable (fun z : ℕ → Z => ∏ i ∈ s, K (z i) (E i)) :=
  s.measurable_prod (fun i hi => (K.measurable_coe (hE i hi)).comp (measurable_pi_apply i))

/-- The product of the conditional laws depends measurably on the base coordinates. -/
theorem measurable_kernelProduct :
    Measurable (fun z : ℕ → Z => Measure.infinitePi (fun i => K (z i))) := by
  apply Measure.measurable_of_measurable_coe
  refine induction_on_inter (C := fun A _ => Measurable (fun z : ℕ → Z =>
    Measure.infinitePi (fun i => K (z i)) A)) boxes_generate boxes_inter ?_ ?_ ?_ ?_
  · simp
  · rintro A ⟨s, E, hE, rfl⟩
    change Measurable (fun z : ℕ → Z => Measure.infinitePi (fun i => K (z i)) ((s : Set ℕ).pi E))
    simp_rw [Measure.infinitePi_pi _ hE]
    exact kernel_box_measurable K s E hE
  · intro A hA h
    simp_rw [measure_compl hA (measure_ne_top _ _), measure_univ]
    exact measurable_const.sub h
  · intro f hd hf h
    simp_rw [measure_iUnion hd hf]
    exact Measurable.tsum h

variable (ξ : Measure (ℕ → Z)) [IsProbabilityMeasure ξ]

/-- Given the base coordinates, sample the coordinates independently
from the corresponding conditional laws. -/
def kernelJoin : Measure (ℕ → X) :=
  ξ.bind (fun z => Measure.infinitePi (fun i => K (z i)))

instance : IsProbabilityMeasure (kernelJoin K ξ) := by
  constructor
  unfold kernelJoin
  rw [Measure.bind_apply MeasurableSet.univ (measurable_kernelProduct K).aemeasurable]
  simp

omit [IsProbabilityMeasure ξ] in
theorem kernelJoin_cylinder (s : Finset ℕ) (E : ℕ → Set X)
    (hE : ∀ i ∈ s, MeasurableSet (E i)) :
    kernelJoin K ξ {y | ∀ i ∈ s, y i ∈ E i} =
      ∫⁻ z, ∏ i ∈ s, K (z i) (E i) ∂ξ := by
  change kernelJoin K ξ ((s : Set ℕ).pi E) = _
  unfold kernelJoin
  rw [Measure.bind_apply (MeasurableSet.pi s.countable_toSet hE)
    (measurable_kernelProduct K).aemeasurable]
  simp_rw [Measure.infinitePi_pi _ hE]

omit [IsProbabilityMeasure ξ] in
theorem kernelJoin_marginal (i : ℕ) :
    (kernelJoin K ξ).map (fun y => y i) = (ξ.map (fun z => z i)).bind K := by
  ext E hE
  rw [Measure.map_apply (measurable_pi_apply i) hE,
    Measure.bind_map (measurable_pi_apply i).aemeasurable K.measurable.aemeasurable,
    Measure.bind_apply (f := fun z : ℕ → Z => K (z i)) hE (K.measurable.comp (measurable_pi_apply i)).aemeasurable]
  have he : (fun y : ℕ → X => y i) ⁻¹' E = {y | ∀ j ∈ ({i} : Finset ℕ), y j ∈ E} := by
    ext y
    simp
  rw [he, kernelJoin_cylinder K ξ {i} (fun _ => E) (fun _ _ => hE)]
  simp

/-- Invariance on the base and equivariance of the conditional laws
imply invariance of the joining under the corresponding powers. -/
theorem kernelJoin_invariant {S : Z → Z} {T : X → X} (hT : Measurable T)
    (hξ : MeasurePreserving (fun z : ℕ → Z => fun i => S^[i] (z i)) ξ ξ)
    (hK : ∀ i : ℕ, ∀ᵐ z ∂ξ, (K (z i)).map (T^[i]) = K (S^[i] (z i))) :
    MeasurePreserving (fun y : ℕ → X => fun i => T^[i] (y i)) (kernelJoin K ξ) (kernelJoin K ξ) := by
  have ht : Measurable (fun y : ℕ → X => fun i => T^[i] (y i)) :=
    Measurable.of_eval (fun i => (hT.iterate i).comp (measurable_pi_apply i))
  refine ⟨ht, ?_⟩
  apply Measure.ext_of_generateFrom_of_iUnion (finiteBoxes X) (fun _ => Set.univ)
    boxes_generate boxes_inter (Set.iUnion_const _) _ (fun _ => measure_ne_top _ _)
  · rintro A ⟨s,E,hE,rfl⟩
    have hm : MeasurableSet {y : ℕ → X | ∀ i ∈ s, y i ∈ E i} :=
      MeasurableSet.pi s.countable_toSet hE
    rw [Measure.map_apply ht hm, kernelJoin_cylinder K ξ s E hE,
      ← hξ.lintegral_comp (kernel_box_measurable K s E hE)]
    let D (i : ℕ) := T^[i] ⁻¹' E i
    have hD : ∀ i ∈ s, MeasurableSet (D i) := fun i hi => (hT.iterate i) (hE i hi)
    change kernelJoin K ξ {y | ∀ i ∈ s, y i ∈ D i} = _
    rw [kernelJoin_cylinder K ξ s D hD]
    apply lintegral_congr_ae
    filter_upwards [ae_all_iff.mpr hK] with z hz
    apply Finset.prod_congr rfl
    intro i hi
    exact (Measure.map_apply (μ := K (z i)) (hT.iterate i) (hE i hi)).symm.trans
      (congrArg (fun μ : Measure X => μ (E i)) (hz i))
  · intro _
    exact ⟨∅, fun _ => Set.univ, fun _ _ => MeasurableSet.univ, by simp⟩

theorem kernelJoin_invariant_of_ac {S : Z → Z} {T : X → X} (hT : Measurable T)
    (hξ : MeasurePreserving (fun z : ℕ → Z => fun i => S^[i] (z i)) ξ ξ)
    {ν : Measure Z} (hν : ∀ i : ℕ, 0 < i → ξ.map (fun z => z i) ≪ ν)
    (hK : ∀ i : ℕ, ∀ᵐ z ∂ν, (K z).map (T^[i]) = K (S^[i] z)) :
    MeasurePreserving (fun y : ℕ → X => fun i => T^[i] (y i)) (kernelJoin K ξ) (kernelJoin K ξ) := by
  apply kernelJoin_invariant K ξ hT hξ
  intro i
  by_cases hi : i = 0
  · subst i
    simp
  · exact ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((hν i (Nat.pos_of_ne_zero hi)).ae_le (hK i))

end
end BLMS

/-!
# Conditional measures on the fibres of a factor

The regular conditional distribution of the identity given the factor
map disintegrates the measure. Its equivariance follows from uniqueness
of a kernel representing the joint distribution.
-/
namespace BLMS
open Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
noncomputable section

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} {ν : Measure Z} [IsProbabilityMeasure μ] {p : X → Z}

def fiberKernel (μ : Measure X) [IsProbabilityMeasure μ] (p : X → Z) : Kernel Z X :=
  condDistrib id p μ

instance : IsMarkovKernel (fiberKernel μ p) := by
  unfold fiberKernel
  infer_instance

theorem fiber_compProd (hp : MeasurePreserving p μ ν) :
    ν.compProd (fiberKernel μ p) = μ.map (fun x => (p x,x)) := by
  rw [← hp.map_eq]
  exact compProd_map_condDistrib hp.measurable.aemeasurable aemeasurable_id

variable [IsProbabilityMeasure ν]

theorem fiber_disintegrate (hp : MeasurePreserving p μ ν) (E : Set X) (hE : MeasurableSet E) :
    (∫⁻ z, fiberKernel μ p z E ∂ν) = μ E := by
  have hm := hE.preimage (measurable_snd : Measurable (@Prod.snd Z X))
  have h := congrArg (fun ρ : Measure (Z × X) => ρ (Prod.snd ⁻¹' E)) (fiber_compProd hp)
  have hf : Measurable (fun x => (p x,x)) := hp.measurable.prodMk measurable_id
  rw [Measure.compProd_apply hm, Measure.map_apply hf hm] at h
  exact h

theorem fiber_ae [StandardBorelSpace Z] (hp : MeasurePreserving p μ ν) :
    ∀ᵐ z ∂ν, ∀ᵐ x ∂fiberKernel μ p z, p x = z := by
  apply Measure.ae_ae_of_ae_compProd (p := fun w : Z × X => p w.2 = w.1)
  rw [fiber_compProd hp]
  refine (ae_map_iff (hp.measurable.prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun (hp.measurable.comp measurable_snd) measurable_fst)).mpr ?_
  exact Eventually.of_forall fun _ => rfl

variable {T : X ≃ᵐ X} {S : Z ≃ᵐ Z}

omit [StandardBorelSpace X] [Nonempty X] in
private theorem comap_equiv (hS : MeasurePreserving S ν ν) (κ : Kernel Z X) [IsMarkovKernel κ] :
    ν.compProd (κ.comap S hS.measurable) = (ν.compProd κ).map (Prod.map S.symm id) := by
  ext E hE
  have h := hE.preimage (S.symm.measurable.prodMap measurable_id)
  rw [Measure.map_apply (S.symm.measurable.prodMap measurable_id) hE, Measure.compProd_apply hE,
    Measure.compProd_apply h, ← hS.lintegral_comp (Kernel.measurable_kernel_prodMk_left (κ := κ) h)]
  refine lintegral_congr (fun z => ?_)
  rw [Kernel.comap_apply]
  congr 1
  ext x
  simp [Prod.map]

theorem fiber_equivariant_ae (hp : MeasurePreserving p μ ν)
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (hcomm : ∀ᵐ x ∂μ, p (T x) = S (p x)) :
    ∀ᵐ z ∂ν, (fiberKernel μ p z).map T = fiberKernel μ p (S z) := by
  let κ := fiberKernel μ p
  have hf : Measurable (fun x => (p x,x)) := hp.measurable.prodMk measurable_id
  have he : ν.compProd (κ.map T) = ν.compProd (κ.comap S hS.measurable) := by
    unfold κ
    rw [Measure.compProd_map hT.measurable, comap_equiv hS, fiber_compProd hp,
      Measure.map_map (measurable_id.prodMap hT.measurable) hf,
      Measure.map_map (S.symm.measurable.prodMap measurable_id) hf]
    let F (x : X) := (S.symm (p x), x)
    have hF : Measurable F := (S.symm.measurable.comp hp.measurable).prodMk measurable_id
    have eq : (μ.map T).map F = μ.map F := by rw [hT.map_eq]
    rw [Measure.map_map hF hT.measurable] at eq
    refine Eq.trans (Measure.map_congr ?_) eq
    filter_upwards [hcomm] with x hx
    simp [F,Prod.map,hx]
  filter_upwards [Kernel.ae_eq_of_compProd_eq he] with z hz
  simpa only [Kernel.map_apply _ hT.measurable, Kernel.comap_apply, κ] using hz

theorem fiber_equivariant (hp : MeasurePreserving p μ ν)
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (hcomm : Function.Semiconj p T S) :
    ∀ᵐ z ∂ν, (fiberKernel μ p z).map T = fiberKernel μ p (S z) :=
  fiber_equivariant_ae hp hT hS (.of_forall hcomm)

theorem fiber_iterate_ae (hp : MeasurePreserving p μ ν)
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (hcomm : ∀ᵐ x ∂μ, p (T x) = S (p x)) (i : ℕ) :
    ∀ᵐ z ∂ν, (fiberKernel μ p z).map (T^[i]) = fiberKernel μ p (S^[i] z) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := (hS.iterate i).quasiMeasurePreserving.ae (fiber_equivariant_ae hp hT hS hcomm)
    filter_upwards [ih, h] with z hz he
    rw [Function.iterate_succ', ← Measure.map_map hT.measurable (hT.measurable.iterate _),
      hz, he, Function.iterate_succ_apply']

theorem fiber_iterate (hp : MeasurePreserving p μ ν)
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (hcomm : Function.Semiconj p T S) (i : ℕ) :
    ∀ᵐ z ∂ν, (fiberKernel μ p z).map (T^[i]) = fiberKernel μ p (S^[i] z) :=
  fiber_iterate_ae hp hT hS (.of_forall hcomm) i
end
end BLMS

/-!
# Marginals of the relatively independent joining

Restriction to a clock cell is compatible with disintegration because
the cell is measurable on the base up to a null set.
-/
namespace BLMS.Joining
open MeasureTheory ProbabilityTheory BLMS.Endpoint
open scoped ENNReal Classical
noncomputable section

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]

theorem fiber_restrict {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ] {p : X → Z}
    (hp : MeasurePreserving p μ ν) {B : Set Z} (hB : MeasurableSet B) :
    (ν.restrict B).bind (fiberKernel μ p) = μ.restrict (p ⁻¹' B) := by
  ext E hE
  have hf : Measurable (fun x => (p x,x)) := hp.measurable.prodMk measurable_id
  rw [Measure.bind_apply hE (fiberKernel μ p).measurable.aemeasurable,
    ← Measure.compProd_apply_prod hB hE, fiber_compProd hp,
    Measure.map_apply hf (hB.prod hE), Measure.restrict_apply hE]
  congr 1
  ext x
  exact and_comm

variable {μ : Measure Symbolic} [IsProbabilityMeasure μ]
    {ξ : Measure (ℕ → Z)}

theorem kernel_marginal (p : Symbolic → Z) (hp : MeasurePreserving p μ ν)
    (hclock : ∀ v : ℕ, 0 < v → ∃ B : Set Z, MeasurableSet B ∧ clock v =ᵐ[μ] p ⁻¹' B)
    (hξ : ∀ v : ℕ, 0 < v → ξ.map (fun y => y v) = ((v:ℝ≥0∞) • μ.restrict (clock v)).map p)
    (v : ℕ) (hv : 0 < v) :
    (kernelJoin (fiberKernel μ p) ξ).map (fun y => y v) = (v : ℝ≥0∞) • μ.restrict (clock v) := by
  obtain ⟨B,hB,he⟩ := hclock v hv
  rw [kernelJoin_marginal, hξ v hv, Measure.restrict_congr_set he,
    Measure.map_smul _ hp.measurable.aemeasurable, ← Measure.restrict_map hp.measurable hB,
    hp.map_eq, Measure.bind_smul _ _ (fiberKernel μ p).measurable.aemeasurable,
    fiber_restrict hp hB]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem kernel_marginal_le (p : Symbolic → Z) (hp : MeasurePreserving p μ ν)
    (hξ : ∀ v : ℕ, 0 < v → ξ.map (fun y => y v) = ((v:ℝ≥0∞) • μ.restrict (clock v)).map p)
    (v : ℕ) (hv : 0 < v) :
    ξ.map (fun y => y v) ≤ (v:ℝ≥0∞) • ν := by
  rw [hξ v hv, Measure.map_smul _ hp.measurable.aemeasurable, ← hp.map_eq]
  intro E
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Measure.map_mono Measure.restrict_le_self hp.measurable E) bot_le

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem kernel_marginal_ac (p : Symbolic → Z) (hp : MeasurePreserving p μ ν)
    (hξ : ∀ v : ℕ, 0 < v → ξ.map (fun y => y v) = ((v:ℝ≥0∞) • μ.restrict (clock v)).map p)
    (v : ℕ) (hv : 0 < v) :
    ξ.map (fun y => y v) ≪ ν := by
  intro E hE
  apply nonpos_iff_eq_zero.mp
  refine (kernel_marginal_le p hp hξ v hv E).trans ?_
  rw [smul_apply, hE, smul_zero]
end
end BLMS.Joining

/-!
# Projection of the measure on the distinguished coordinate

After conditioning the joining on the prescribed cylinder, the image
on the base is obtained by multiplying the conditional probabilities
and projecting to the distinguished coordinate.
-/
namespace BLMS.Joining
open MeasureTheory ProbabilityTheory Finset BLMS.Endpoint
open scoped Classical ENNReal
noncomputable section

variable {Z : Type*} [MeasurableSpace Z]

def probOf (μ : Measure Symbolic) [IsProbabilityMeasure μ] (p : Symbolic → Z)
    (E : Set Symbolic) (z : Z) : ℝ := (fiberKernel μ p z).real E

def weight (μ : Measure Symbolic) [IsProbabilityMeasure μ] (p : Symbolic → Z)
    (a : ℕ) (D : Finset ℕ) (U : ℕ → Set Symbolic) (F : Set Symbolic) (y : ℕ → Z) : ℝ :=
  probOf μ p F (y a) * ∏ v ∈ D, probOf μ p (U v) (y v)

variable {μ : Measure Symbolic} [IsProbabilityMeasure μ]
    {p : Symbolic → Z} {J : ProbabilityMeasure Space}
    {a : ℕ} {D : Finset ℕ} {U : ℕ → Set Symbolic} {F : Set Symbolic}

lemma probOf_measurable (μ : Measure Symbolic) [IsProbabilityMeasure μ]
    (p : Symbolic → Z) (hF : MeasurableSet F) : Measurable (probOf μ p F) :=
  ((fiberKernel μ p).measurable_coe hF).ennreal_toReal

lemma probOf_mem (μ : Measure Symbolic) [IsProbabilityMeasure μ]
    (p : Symbolic → Z) (F : Set Symbolic) (z : Z) : probOf μ p F z ∈ Set.Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

lemma weight_measurable (μ : Measure Symbolic) [IsProbabilityMeasure μ]
    (p : Symbolic → Z) (a : ℕ) (D : Finset ℕ) (hU : ∀ i, MeasurableSet (U i))
    (hF : MeasurableSet F) : Measurable (weight μ p a D U F) :=
  ((probOf_measurable μ p hF).comp (measurable_pi_apply a)).mul
    (D.measurable_prod (fun i _ => (probOf_measurable μ p (hU i)).comp (measurable_pi_apply i)))

lemma weight_mem (μ : Measure Symbolic) [IsProbabilityMeasure μ] (p : Symbolic → Z)
    (a : ℕ) (D : Finset ℕ) (U : ℕ → Set Symbolic) (F : Set Symbolic) (y : ℕ → Z) :
    weight μ p a D U F y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (probOf_mem _ _ _ _).1 (prod_nonneg fun _ _ => (probOf_mem _ _ _ _).1),
    (mul_le_of_le_one_right (probOf_mem μ p F (y a)).1
      (prod_le_one₀ (fun _ _ => (probOf_mem _ _ _ _).1) (fun _ _ => (probOf_mem _ _ _ _).2))).trans
        (probOf_mem μ p F (y a)).2⟩

lemma ofReal_weight (μ : Measure Symbolic) [IsProbabilityMeasure μ] (p : Symbolic → Z)
    (a : ℕ) (D : Finset ℕ) (U : ℕ → Set Symbolic) (F : Set Symbolic) (y : ℕ → Z) :
    ENNReal.ofReal (weight μ p a D U F y) =
      fiberKernel μ p (y a) F * ∏ i ∈ D, fiberKernel μ p (y i) (U i) := by
  rw [weight, ENNReal.ofReal_mul (probOf_mem _ _ _ _).1,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => (probOf_mem _ _ _ _).1)]
  simp only [probOf, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

variable [StandardBorelSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
    {ξ : Measure (ℕ → Z)}

theorem anchor_push (hp : MeasurePreserving p μ ν)
    (hac : ∀ i : ℕ, 0 < i → ξ.map (fun y => y i) ≪ ν)
    (hJ : (J : Measure Space) = kernelJoin (fiberKernel μ p) ξ)
    (ha : 0 < a) (hD : ∀ i ∈ D, a < i) (hU : ∀ i, MeasurableSet (U i))
    (hF : MeasurableSet F) :
    ((anchor J a D U).restrict F).map p =
      (ξ.withDensity (fun y => ENNReal.ofReal (weight μ p a D U F y))).map (fun y => y a) := by
  ext B hB
  let E (i : ℕ) := if i = a then p ⁻¹' B ∩ F else U i
  have hB' := hB.preimage hp.measurable
  have hE (i : ℕ) (_ : i ∈ insert a D) : MeasurableSet (E i) := by
    unfold E
    split
    · exact hB'.inter hF
    · exact hU _
  have hnot : a ∉ D := fun h => (hD a h).false
  have other (i) (hi : i ∈ D) : E i = U i := ite_eq_right (hD i hi).ne'
  have he : (fun y : Space => y a) ⁻¹' (p ⁻¹' B ∩ F) ∩ cylinder D U =
      {y : Space | ∀ i ∈ insert a D, y i ∈ E i} := by
    ext y
    constructor
    · rintro ⟨hy,hu⟩ i hi
      rcases mem_insert.mp hi with rfl | hi
      · simpa only [E, ite_true, Set.mem_preimage] using hy
      · rw [other i hi]
        exact hu i hi
    · intro hy
      refine ⟨?_,fun i hi => ?_⟩
      · simpa only [E, ite_true, Set.mem_preimage] using hy a (mem_insert_self _ _)
      · rw [← other i hi]
        exact hy i (mem_insert_of_mem hi)
  have hme := hB.preimage (measurable_pi_apply (X := fun _ : ℕ => Z) a)
  rw [Measure.map_apply hp.measurable hB, Measure.restrict_apply hB', anchor,
    Measure.map_apply (measurable_pi_apply a) (hB'.inter hF),
    Measure.restrict_apply ((hB'.inter hF).preimage (measurable_pi_apply a)),
    he, hJ, kernelJoin_cylinder _ _ _ E hE,
    Measure.map_apply (measurable_pi_apply a) hB, withDensity_apply _ hme,
    ← lintegral_indicator hme]
  have hπ := ae_of_ae_map (measurable_pi_apply a).aemeasurable ((hac a ha).ae_le (fiber_ae hp))
  apply lintegral_congr_ae
  filter_upwards [hπ] with y hy
  have htail : (∏ i ∈ D, fiberKernel μ p (y i) (E i)) =
      ∏ i ∈ D, fiberKernel μ p (y i) (U i) :=
    prod_congr rfl fun i hi => by rw [other i hi]
  rw [prod_insert hnot, htail, show E a = p ⁻¹' B ∩ F by simp [E]]
  by_cases hb : y a ∈ B
  · have h : (p ⁻¹' B ∩ F) =ᵐ[fiberKernel μ p (y a)] F := by
      filter_upwards [hy] with x hx
      simp [Set.mem_preimage, hx, hb]
    rw [Set.indicator_of_mem (show y ∈ (fun x : ℕ → Z => x a) ⁻¹' B from hb),
      ofReal_weight, measure_congr h]
  · have h : (p ⁻¹' B ∩ F) =ᵐ[fiberKernel μ p (y a)] (∅ : Set Symbolic) := by
      filter_upwards [hy] with x hx
      simp [Set.mem_preimage, hx, hb]
    rw [Set.indicator_of_notMem (show y ∉ (fun x : ℕ → Z => x a) ⁻¹' B from hb),
      measure_congr h, measure_empty, zero_mul]
end
end BLMS.Joining

/-!
# Simultaneous powers in a compact factor

Unique ergodicity on the two-parameter orbit closures suffices to
construct the joining. Genericity along intervals of arbitrary left
endpoints identifies each positive-speed marginal.
-/
namespace BLMS.FactorOrbit
open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [CompactSpace Z] [SecondCountableTopology Z] [TopologicalSpace.MetrizableSpace Z]

def UniqueOrbits (S : Z ≃ₜ Z) (z : Z) : Prop :=
  ∀ (a : ℕ) (D : Finset ℕ), 0 < a → (∀ v ∈ D, a < v) →
    ContinuousComparison.UniqueOnOrbit S a
      (fun i : Fin D.card => (D.equivFin.symm i).val - a) z

local instance : BorelSpace (ℕ → Z) := Pi.borelSpace (X := fun _ : ℕ => Z)

private def trajectory (S : Z ≃ₜ Z) (n : ℕ) (z : Z) : ℕ → Z := fun v => S^[v*n] z
private def shift (S : Z ≃ₜ Z) (y : ℕ → Z) (v : ℕ) := S^[v] (y v)

omit [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z] [SecondCountableTopology Z]
  [TopologicalSpace.MetrizableSpace Z] in
private lemma continuous_shift (S : Z ≃ₜ Z) : Continuous (shift S) :=
  continuous_pi fun v => (S.continuous.iterate v).comp (continuous_apply v)

omit [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z] [SecondCountableTopology Z]
  [TopologicalSpace.MetrizableSpace Z] in
private lemma trajectory_next (S : Z ≃ₜ Z) (n : ℕ) (z : Z) :
    shift S (trajectory S n z) = trajectory S (n+1) z := by
  ext1 v
  unfold trajectory shift
  rw [Nat.mul_succ, add_comm, Function.iterate_add_apply]

private def UniqueTrajectory (S : Z ≃ₜ Z) (z : Z) : Prop :=
  ∀ J K : ProbabilityMeasure (ℕ → Z),
    (J : Measure (ℕ → Z)) (closure (Set.range (fun n => trajectory S n z)))ᶜ = 0 →
    (K : Measure (ℕ → Z)) (closure (Set.range (fun n => trajectory S n z)))ᶜ = 0 →
    MeasurePreserving (shift S) (J : Measure (ℕ → Z)) J →
    MeasurePreserving (shift S) (K : Measure (ℕ → Z)) K → J = K

namespace FiniteProjection
open ContinuousComparison Joining.PairProjection
local instance (k : ℕ) : BorelSpace (Fin k → Z) :=
  Pi.borelSpace (X := fun _ : Fin k => Z)
local instance (k : ℕ) : BorelSpace (ContinuousComparison.Space Z k) :=
  Prod.borelSpace (α:=Z) (β:=(Fin (k+1) → Z) × (Fin k → Z))
variable (S : Z ≃ₜ Z) (D : Finset ℕ)

private def gaps (i : Fin D.card) := (D.equivFin.symm i).val - 1

private abbrev up := first S 1 (gaps D)
private abbrev across := second S 1 (gaps D)

private def lift (x : Z) (y : (ℕ → Z)) : ContinuousComparison.Space Z D.card :=
  (x,fun i => y (speeds 1 (gaps D) i),fun _ => y 1)

private def trim (x : Z) (w : ContinuousComparison.Space Z D.card) : (ℕ → Z) :=
  fun v => if v = 1 then w.2.1 0
    else if h : v ∈ D then w.2.1 (D.equivFin ⟨v,h⟩).succ else x

omit [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z] [SecondCountableTopology Z]
  [TopologicalSpace.MetrizableSpace Z] in
private lemma cts_trim (x : Z) : Continuous (trim D x) := by
  refine continuous_pi fun v => ?_
  by_cases h : v = 1
  · simp only [trim,h,ite_true]
    fun_prop
  · by_cases hv : v ∈ D
    · simp only [trim,ite_eq_right h,dite_eq_left hv]
      fun_prop
    · simp only [trim,ite_eq_right h,dite_eq_right hv]
      exact continuous_const

omit [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z] [SecondCountableTopology Z]
  [TopologicalSpace.MetrizableSpace Z] in
private lemma lift_shift (x : Z) (y : (ℕ → Z)) :
    lift D x (shift S y) = across S D (lift D x y) := rfl

omit [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z] [SecondCountableTopology Z]
  [TopologicalSpace.MetrizableSpace Z] in
private lemma lift_mem (x : Z) (y : (ℕ → Z))
    (hy : y ∈ closure (Set.range (fun n => trajectory S n x))) :
    lift D x y ∈ plane (up S D) (across S D) (ContinuousComparison.start x) := by
  have hmap : Set.MapsTo (lift D x) (Set.range (fun n => trajectory S n x))
      (Set.range (fun p : ℕ × ℕ => (up S D)^[p.1] ((across S D)^[p.2] (ContinuousComparison.start x)))) := by
    rintro _ ⟨n,rfl⟩
    refine ⟨(0,n),?_⟩
    change (across S D)^[n] (ContinuousComparison.start x) = lift D x (trajectory S n x)
    induction n with
    | zero =>
      unfold lift
      simp [trajectory,ContinuousComparison.start]
    | succ n ih => rw [Function.iterate_succ_apply',ih,← lift_shift,trajectory_next]
  have hcont : Continuous (lift D x) := by unfold lift; fun_prop
  exact hmap.closure hcont hy

omit [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z] [SecondCountableTopology Z]
  [TopologicalSpace.MetrizableSpace Z] in
private lemma trim_lift (hS : ∀ v ∈ D, 1 < v)
    (x : Z) (y : (ℕ → Z)) (v : ℕ) (hv : v ∈ D) :
    trim D x (lift D x y) v = y v := by
  have h := hS v hv
  simp [trim,lift,speeds,gaps,h.ne',hv,Nat.add_sub_of_le h.le]

private lemma finite_mean (x : Z)
    (hu : UniqueOnOrbit S 1 (gaps D) x)
    (f : BoundedContinuousFunction (ℕ → Z) ℝ) :
    ∃ c : ℝ, ∀ y ∈ closure (Set.range (fun n => trajectory S n x)),
      Tendsto (fun M => (∑ j ∈ range M,
        f (trim D x (lift D x ((shift S)^[j] y)))) / (M:ℝ)) atTop (𝓝 c) := by
  have h₁ : Continuous (up S D) := by unfold up first; fun_prop
  have h₂ : Continuous (across S D) := by unfold across second; fun_prop
  have hc : Function.Commute (up S D) (across S D) :=
    fun w => Prod.ext rfl (Prod.ext rfl
      (funext fun i => (Function.Commute.refl S).iterate_iterate (gaps D i) 1 (w.2.2 i)))
  obtain ⟨c,h⟩ := common h₁ h₂ hc (ContinuousComparison.start x) hu (fun w => f (trim D x w))
    (f.continuous.comp (cts_trim D x)) (fun _ => rfl)
  refine ⟨c,?_⟩
  intro y hy
  have e (j : ℕ) : lift D x ((shift S)^[j] y) = (across S D)^[j] (lift D x y) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',lift_shift,ih,Function.iterate_succ_apply']
  simp only [e]
  exact h _ (lift_mem S D x y hy)

private lemma finite_integral (x : Z) (f : BoundedContinuousFunction (ℕ → Z) ℝ)
    (J : ProbabilityMeasure (ℕ → Z))
    (hs : (J : Measure (ℕ → Z)) (closure (Set.range (fun n => trajectory S n x)))ᶜ = 0)
    (hi : MeasurePreserving (shift S) (J : Measure (ℕ → Z)) J)
    {c : ℝ}
    (ht : ∀ y ∈ closure (Set.range (fun n => trajectory S n x)),
      Tendsto (fun M => (∑ j ∈ range M,
        f (trim D x (lift D x ((shift S)^[j] y)))) / (M:ℝ)) atTop (𝓝 c)) :
    (∫ y, f (trim D x (lift D x y)) ∂(J : Measure (ℕ → Z))) = c := by
  let F (y : (ℕ → Z)) := f (trim D x (lift D x y))
  have hF : Continuous F := f.continuous.comp ((cts_trim D x).comp (by unfold lift; fun_prop))
  let V (n : ℕ) (y : (ℕ → Z)) := (∑ j ∈ range n, F ((shift S)^[j] y)) / (n:ℝ)
  have hc (j : ℕ) : Continuous (fun y => F ((shift S)^[j] y)) := hF.comp ((continuous_shift S).iterate j)
  have hv (n : ℕ) : Continuous (V n) :=
    (continuous_finsetSum _ (fun j _ => hc j)).div_const _
  have hb (n : ℕ) : ∀ᵐ y ∂(J : Measure (ℕ → Z)), ‖V n y‖ ≤ ‖f‖ := by
    filter_upwards with y
    by_cases hn : n = 0
    · simp [V,hn]
    have hpos : (0:ℝ) < n := by positivity
    unfold V
    rw [norm_div,Real.norm_of_nonneg hpos.le,div_le_iff₀ hpos,mul_comm]
    refine (norm_sum_le _ _).trans ?_
    simpa only [card_range,nsmul_eq_mul] using
      sum_le_card_nsmul (range n) (fun j => ‖F ((shift S)^[j] y)‖) ‖f‖
        (fun j _ => f.norm_coe_le_norm (trim D x (lift D x ((shift S)^[j] y))))
  have hm : ∀ᵐ y ∂(J : Measure (ℕ → Z)), y ∈ closure (Set.range (fun n => trajectory S n x)) :=
    ae_iff.mpr hs
  have hlim := tendsto_integral_of_dominated_convergence (μ := (J : Measure (ℕ → Z)))
    (F := V) (f := fun _ => c) (fun _ => ‖f‖) (fun n => (hv n).aestronglyMeasurable)
    (integrable_const _) hb (hm.mono ht)
  rw [integral_const,probReal_univ,one_smul] at hlim
  have hV : Tendsto (fun n => ∫ y, V n y ∂(J : Measure (ℕ → Z))) atTop
      (𝓝 (∫ y, F y ∂(J : Measure (ℕ → Z)))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have he (j : ℕ) : (∫ y, F ((shift S)^[j] y) ∂(J : Measure (ℕ → Z))) =
        ∫ y, F y ∂(J : Measure (ℕ → Z)) := by
      rw [← integral_map (hi.iterate j).measurable.aemeasurable
        hF.aestronglyMeasurable,(hi.iterate j).map_eq]
    unfold V
    rw [integral_div, integral_finsetSum _ (fun j _ =>
      (hc j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp only [he,sum_const,card_range,nsmul_eq_mul]
    field_simp
  exact tendsto_nhds_unique hV hlim

private def levels (n : ℕ) := Ioc 1 n

omit [CompactSpace Z] in
private lemma restore (x : Z) (f : BoundedContinuousFunction (ℕ → Z) ℝ)
    (J : ProbabilityMeasure (ℕ → Z))
    (hs : (J : Measure (ℕ → Z)) (closure (Set.range (fun n => trajectory S n x)))ᶜ = 0) :
    Tendsto (fun n => ∫ y, f (trim (levels n) x (lift (levels n) x y))
      ∂(J : Measure (ℕ → Z))) atTop (𝓝 (∫ y, f y ∂(J : Measure (ℕ → Z)))) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) ?_
    (integrable_const _) (fun i => .of_forall fun y => f.norm_coe_le_norm _) ?_
  · intro n
    exact (f.continuous.comp ((cts_trim _ x).comp
      (show Continuous (lift (levels n) x) by unfold lift; fun_prop))).aestronglyMeasurable
  · have hm : ∀ᵐ y ∂(J : Measure (ℕ → Z)), y ∈ closure (Set.range (fun n => trajectory S n x)) :=
      ae_iff.mpr hs
    filter_upwards [hm] with y hy
    have hzero : y 0 = x := by
      have hcl : IsClosed {w : (ℕ → Z) | w 0 = x} :=
        isClosed_eq (continuous_apply 0) continuous_const
      refine closure_minimal ?_ hcl hy
      rintro _ ⟨k,rfl⟩
      simp [trajectory]
    apply (f.continuous.tendsto y).comp
    refine tendsto_pi_nhds.mpr fun v => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop v] with n hn
    by_cases hv : 1 < v
    · exact (trim_lift (levels n) (fun _ h => (mem_Ioc.mp h).1) x y v
        (mem_Ioc.mpr ⟨hv,hn⟩)).symm
    · rcases (show v = 0 ∨ v = 1 by omega) with rfl|rfl
      · simp [trim,levels,hzero]
      · rfl


end FiniteProjection
open FiniteProjection

private theorem unique (S : Z ≃ₜ Z) (z : Z) (hu : UniqueOrbits S z) :
    UniqueTrajectory S z := by
  intro J K hj hk hi ht
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  refine tendsto_nhds_unique (restore S z f J hj)
    ((restore S z f K hk).congr' (.of_forall fun n => ?_))
  let D := levels n
  obtain ⟨c,hc⟩ := finite_mean S D z (hu 1 D one_pos (fun _ hz => (mem_Ioc.mp hz).1)) f
  exact (finite_integral S D z f K hk ht hc).trans (finite_integral S D z f J hj hi hc).symm

/-- Any sequence of sufficiently long intervals admits a subsequence
giving the same joint averages as the initial segments. -/
private lemma subsequence (S : Z ≃ₜ Z) (z : Z) (hu : UniqueTrajectory S z)
    (ξ : ProbabilityMeasure (ℕ → Z))
    (hs : (ξ : Measure (ℕ → Z)) (closure (Set.range (fun n => trajectory S n z)))ᶜ = 0)
    (hi : MeasurePreserving (shift S) (ξ : Measure (ℕ → Z)) ξ)
    (l r : ℕ → ℕ) (hlen : Tendsto (fun N => r N - l N) atTop atTop) :
    ∃ p : ℕ → ℕ, Tendsto p atTop atTop ∧ ∀ f : (ℕ → Z) → ℝ, Continuous f →
      Tendsto (fun i => (∑ j ∈ Ioc (l (p i)) (r (p i)), f (trajectory S j z)) /
        ((Ioc (l (p i)) (r (p i))).card:ℝ)) atTop
        (𝓝 (∫ y, f y ∂(ξ : Measure (ℕ → Z)))) := by
  choose k hk hk' using fun i : ℕ =>
    ((eventually_ge_atTop i).and (hlen.eventually (eventually_gt_atTop 0))).exists
  have hk₁ : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hp (i : ℕ) : l (k i) < r (k i) := by have := hk' i; omega
  let w (n _ : ℕ) := trajectory S n z
  obtain ⟨η,φ,hφ,hη⟩ := CompactSpace.tendsto_subseq
    (fun i => Shear.sample w (hp i) (Nat.succ_pos i))
  have hct : Tendsto (fun i => Shear.sample w (hp (φ i)) (Nat.succ_pos (φ i)))
      atTop (𝓝 η) := hη
  have hφ' := hφ.tendsto_atTop
  have hp' := hk₁.comp hφ'
  have hφ₁ : Tendsto (fun i => φ i + 1) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_succ (φ i)) hφ'
  have hinv := Shear.both (fun i => hp (φ i)) (fun i => Nat.succ_pos (φ i))
    (hlen.comp hp') hφ₁ hct (continuous_shift S) continuous_id
    (fun n _ => trajectory_next S n z) (fun _ _ => rfl)
  have hsup : (η : Measure (ℕ → Z)) (closure (Set.range (fun n => trajectory S n z)))ᶜ = 0 :=
    Shear.supported (fun i => hp (φ i)) (fun i => Nat.succ_pos (φ i)) hct
      isClosed_closure (fun n _ => subset_closure ⟨n,rfl⟩)
  obtain rfl := hu η ξ hsup hs hinv.1 hi
  refine ⟨k ∘ φ,hp',fun f hf => ?_⟩
  let F := BoundedContinuousFunction.mkOfCompact (⟨f,hf⟩ : C((ℕ → Z),ℝ))
  have hf' := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hct F
  refine hf'.congr' (Eventually.of_forall fun i => ?_)
  rw [Shear.sample_integral]
  change Shear.box (l (k (φ i))) (r (k (φ i))) (φ i + 1) (fun n _ => f (trajectory S n z)) = _
  simp only [Shear.box,sum_const,card_range,nsmul_eq_mul,← Finset.mul_sum,
    Function.comp_apply, Nat.card_Ioc]
  rw [mul_comm _ (((φ i + 1 : ℕ) : ℝ)), mul_div_mul_left _ _ (by positivity)]

/-- The empirical law of all positive powers is invariant under advancing
each coordinate by its own speed. Its marginal at v is the weak limit of
the prescribed interval averages of the v-th power, even when the
intervals depend on v. -/
theorem factor_orbit (S : Z ≃ₜ Z) (z : Z) (hu : UniqueOrbits S z)
    (ν : ℕ → Measure Z) (l r : ℕ → ℕ → ℕ)
    (hlen : ∀ v : ℕ, 0 < v → Tendsto (fun N => r v N - l v N) atTop atTop)
    (hgen : ∀ v : ℕ, 0 < v → ∀ f : Z → ℝ, Continuous f →
      Tendsto (fun N => (∑ j ∈ Ioc (l v N) (r v N), f (S^[v*j] z)) /
        ((Ioc (l v N) (r v N)).card:ℝ)) atTop (𝓝 (∫ x, f x ∂(ν v)))) :
    ∃ ξ : ProbabilityMeasure (ℕ → Z),
      MeasurePreserving (fun y v => S^[v] (y v)) (ξ : Measure (ℕ → Z)) ξ ∧
      (∀ f : (ℕ → Z) → ℝ, Continuous f →
        Tendsto (fun M => (∑ j ∈ range M, f (fun v => S^[v*j] z)) / (M:ℝ)) atTop
          (𝓝 (∫ y, f y ∂(ξ : Measure (ℕ → Z))))) ∧
      ∀ v : ℕ, 0 < v → (ξ : Measure (ℕ → Z)).map (fun y => y v) = ν v := by
  have huniq := unique S z hu
  let w (n : ℕ) := trajectory S n z
  have hw (n : ℕ) : shift S (w n) = w (n+1) := trajectory_next S n z
  obtain ⟨ξ,_,hs,hi,_⟩ := Joining.orbit_limit (continuous_shift S) w hw
    (fun n => n+1) (fun n => Nat.succ_pos n)
    (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id)
  refine ⟨ξ,hi,Joining.orbit_generic (continuous_shift S) w hw ξ
    (fun η hη hη' => huniq η ξ hη hs hη' hi),?_⟩
  intro v hv
  obtain ⟨p,hp,ht⟩ := subsequence S z huniq ξ hs hi (l v) (r v) (hlen v hv)
  have hcoord (f : Z → ℝ) (hf : Continuous f) :
      (∫ y, f (y v) ∂(ξ : Measure (ℕ → Z))) = ∫ x, f x ∂(ν v) :=
    tendsto_nhds_unique (ht _ (hf.comp (continuous_apply v))) ((hgen v hv f hf).comp hp)
  have : IsFiniteMeasure (ν v) := by
    have hone := hcoord (fun _ => 1) continuous_const
    rw [integral_const, integral_const,probReal_univ,one_smul,smul_eq_mul,mul_one,
      measureReal_def] at hone
    exact ⟨lt_top_iff_ne_top.mpr fun eq => by simp [eq] at hone⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (measurable_pi_apply v).aemeasurable f.continuous.aestronglyMeasurable]
  exact hcoord f f.continuous

end
end BLMS.FactorOrbit

namespace BLMS.FactorOrbit

open MeasureTheory Finset Filter Topology
open scoped ENNReal
noncomputable section

variable (a : ℕ) (D : Finset ℕ)

def c (i : Fin D.card) : ℕ := (D.equivFin.symm i).val - a

def co : Fin (D.card + 1) → ℕ := Fin.cons a (fun i => a + c a D i)

@[simp] lemma co_zero : co a D 0 = a := rfl

lemma co_succ (hD : ∀ v ∈ D, a < v) (i : Fin D.card) :
    co a D i.succ = (D.equivFin.symm i).val := by
  simp only [co, Fin.cons_succ, c, Nat.add_sub_of_le (hD _ (D.equivFin.symm i).property).le]

lemma c_pos (hD : ∀ v ∈ D, a < v) (i : Fin D.card) : 0 < c a D i :=
  Nat.sub_pos_of_lt (hD _ (D.equivFin.symm i).property)

lemma prod_co (hD : ∀ v ∈ D, a < v) {M : Type*} [CommMonoid M] (f : ℕ → M) :
    (∏ i : Fin D.card, f (co a D i.succ)) = ∏ i ∈ D, f i := by
  simp only [co_succ a D hD]
  exact (D.equivFin.symm.prod_comp (fun j => f j.val)).trans (prod_coe_sort D f)

variable {Z : Type}

def project (y : ℕ → Z) (i : Fin (D.card + 1)) : Z := y (co a D i)

lemma continuous_project [TopologicalSpace Z] : Continuous (project (Z := Z) a D) :=
  continuous_pi fun i => continuous_apply (co a D i)

variable [MeasurableSpace Z]

lemma measurable_project : Measurable (project (Z := Z) a D) :=
  Measurable.of_eval fun i => measurable_pi_apply (co a D i)

def projected (ξ : Measure (ℕ → Z)) : Measure (Fin (D.card + 1) → Z) :=
  ξ.map (project a D)

instance (ξ : Measure (ℕ → Z)) [IsProbabilityMeasure ξ] :
    IsProbabilityMeasure (projected a D ξ) := by
  constructor
  unfold projected
  rw [Measure.map_apply (measurable_project a D) MeasurableSet.univ, Set.preimage_univ, measure_univ]

variable [TopologicalSpace Z] [BorelSpace Z] [SecondCountableTopology Z]

local instance (k : ℕ) : BorelSpace (Fin k → Z) :=
  Pi.borelSpace (X := fun _ : Fin k => Z)

/-- Project the joint orbit to the anchor and the finitely many larger speeds.
The marginal bounds, the genericity identity and the invariance all descend. -/
theorem projection (ha : 0 < a) (S : Z → Z) (hS : Measurable S) (z : Z)
    {ξ : Measure (ℕ → Z)} {ν : Measure Z}
    (hdom : ∀ v : ℕ, 0 < v → ξ.map (fun y => y v) ≤ (v:ℝ≥0∞) • ν)
    (hinv : MeasurePreserving (fun y v => S^[v] (y v)) ξ ξ)
    (hgen : ∀ f : (ℕ → Z) → ℝ, Continuous f →
      Tendsto (fun M => (∑ j ∈ range M, f (fun v => S^[v*j] z)) / (M:ℝ)) atTop
        (𝓝 (∫ y, f y ∂ξ))) :
    Approx.Marginals (projected a D ξ) ν (co a D) ∧
    (∀ f : (Fin (D.card+1) → Z) → ℝ, Continuous f →
      Tendsto (fun M => (∑ j ∈ range M, f (ContinuousComparison.orbit S a (c a D) z j)) / (M:ℝ))
        atTop (𝓝 (∫ y, f y ∂projected a D ξ))) ∧
    MeasurePreserving (step S (co a D)) (projected a D ξ) (projected a D ξ) := by
  have hm := measurable_project (Z := Z) a D
  refine ⟨fun i => ?_, fun f hf => ?_, ?_⟩
  · unfold projected
    rw [Measure.map_map (measurable_pi_apply i) hm]
    apply hdom (co a D i)
    cases i using Fin.cases with
    | zero => exact ha
    | succ i => exact Nat.add_pos_left ha _
  · unfold projected
    rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
    exact hgen (f ∘ project a D) (hf.comp (continuous_project a D))
  · have hs : Measurable (step S (co a D)) :=
      Measurable.of_eval fun i => (hS.iterate (co a D i)).comp (measurable_pi_apply i)
    refine ⟨hs, ?_⟩
    unfold projected
    rw [Measure.map_map hs hm]
    exact ((show MeasurePreserving (project a D) ξ (ξ.map (project a D)) from
      ⟨hm, rfl⟩).comp hinv).map_eq

end
end BLMS.FactorOrbit

namespace BLMS.FactorOrbit

open Finset MeasureTheory
noncomputable section

variable {Z : Type}

def coeff (a : ℕ) (D : Finset ℕ) (u : ℕ → Z → ℝ) (i : Fin D.card) :=
  u (co a D i.succ)

def box (a : ℕ) (D : Finset ℕ) (h : Z → ℝ) (u : ℕ → Z → ℝ) (y : Fin (D.card+1) → Z) :=
  h (y 0) * ∏ i, coeff a D u i (y i.succ)

variable {a : ℕ} {D : Finset ℕ} {h : Z → ℝ} {u : ℕ → Z → ℝ}

lemma box_project (hD : ∀ i ∈ D, a < i) (y : ℕ → Z) :
    box a D h u (project a D y) = h (y a) * ∏ i ∈ D, u i (y i) :=
  congrArg (h (y a) * ·) (prod_co a D hD (fun i => u i (y i)))

variable [MeasurableSpace Z] {ξ : Measure (ℕ → Z)}

lemma box_unit (a : ℕ) (D : Finset ℕ) (hh : Approx.UnitFun h) (hu : ∀ i, Approx.UnitFun (u i)) :
    Approx.UnitFun (box a D h u) := by
  apply Approx.UnitFun.mul (hh.comp (q := fun y : Fin (D.card+1) → Z => y 0)
    (measurable_pi_apply 0))
  exact Approx.UnitFun.prod univ
    (u := fun i : Fin D.card => fun y : Fin (D.card+1) → Z => coeff a D u i (y i.succ))
    (fun i => (hu (co a D i.succ)).comp (measurable_pi_apply i.succ))

theorem box_integral (hD : ∀ i ∈ D, a < i)
    (hh : Approx.UnitFun h) (hu : ∀ i, Approx.UnitFun (u i)) :
    (∫ y, box a D h u y ∂(projected a D ξ)) = ∫ y, h (y a) * ∏ i ∈ D, u i (y i) ∂ξ := by
  unfold projected
  rw [integral_map (measurable_project a D).aemeasurable
    (box_unit a D hh hu).meas.aestronglyMeasurable]
  simp_rw [box_project hD]

theorem weighted_integral (hD : ∀ i ∈ D, a < i)
    (hh : Approx.UnitFun h) (hu : ∀ i, Approx.UnitFun (u i))
    {S : Z → Z} (hs : Measurable S) (b : ℕ → ℝ) (n : ℕ) :
    Approx.weighted S (c a D) (projected a D ξ) (box a D h u) b (coeff a D u) n =
      b n * ∫ y, (h (y a) * ∏ i ∈ D, u i (y i)) * ∏ i ∈ D, u i (S^[(i-a)*n] (y a)) ∂ξ := by
  have hm : Measurable (fun y : Fin (D.card+1) → Z =>
      box a D h u y * b n * ∏ i, coeff a D u i (S^[c a D i*n] (y 0))) := by
    refine ((box_unit a D hh hu).meas.mul_const _).mul ?_
    exact univ.measurable_prod (fun i _ => (hu (co a D i.succ)).meas.comp
      ((hs.iterate _).comp (measurable_pi_apply 0)))
  unfold Approx.weighted projected
  rw [integral_map (measurable_project a D).aemeasurable hm.aestronglyMeasurable,
    ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  have he := prod_co a D hD (fun i => u i (S^[(i-a)*n] (y a)))
  simp only [co_succ a D hD] at he
  dsimp only
  rw [box_project hD, mul_comm _ (b n), mul_assoc]
  simp only [coeff, project, co_succ a D hD, co_zero, c, he]

end
end BLMS.FactorOrbit

/-!
# Genericity on the graph of a distal factor

We first choose a generic point for a countable dense set of continuous
tests. Compactness of the closure of the powers and surjectivity of their
pointwise limits give an initial factor coordinate over the given symbolic
point. Finite segments now approximate each test average.
-/
namespace BLMS.FactorOrbit
open Filter MeasureTheory Topology Finset Endpoint
open scoped Classical
noncomputable section

section Averages
variable {X : Type*} [TopologicalSpace X]

private def av (T : X → X) (n : ℕ) (f : C(X,ℝ)) (x : X) : ℝ :=
  (∑ j ∈ range n, f (T^[j] (T x))) / (n:ℝ)

private lemma av_cts {T : X → X} (hT : Continuous T) (n : ℕ) (f : C(X,ℝ)) :
    Continuous (av T n f) := by
  unfold av
  fun_prop

variable [CompactSpace X]

private lemma av_dist (T : X → X) (n : ℕ) (f g : C(X,ℝ)) (x : X) :
    dist (av T n f x) (av T n g x) ≤ dist f g := by
  by_cases hn : n = 0
  · simp [hn,av,dist_nonneg]
  have h : (0:ℝ) < n := by positivity
  unfold av
  rw [Real.dist_eq,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos h,div_le_iff₀ h,mul_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hv (j : ℕ) (_ : j ∈ range n) :
      |f (T^[j] (T x)) - g (T^[j] (T x))| ≤ dist f g := by
    rw [← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist _
  simpa only [sum_const,nsmul_eq_mul,card_range] using Finset.sum_le_sum hv

variable [MeasurableSpace X] [BorelSpace X] {m : Measure X} [IsProbabilityMeasure m]

private lemma integral_dist (f g : C(X,ℝ)) :
    dist (∫ u, f u ∂m) (∫ u, g u ∂m) ≤ dist f g := by
  have hi (F : C(X,ℝ)) : Integrable F m :=
    F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [dist_eq_norm,← integral_sub (hi f) (hi g)]
  have hb : ∀ᵐ x ∂m, ‖f x - g x‖ ≤ dist f g := by
    filter_upwards with x
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist _
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hb

private lemma shadow {T : X → X} (hT : Continuous T) {x y : X}
    (hy : y ∈ closure (Set.range (fun k => T^[k] x)))
    {d : ℕ → C(X,ℝ)} (hd : DenseRange d)
    (ht : ∀ i, Tendsto (fun n => av T n (d i) y) atTop (𝓝 (∫ u, d i u ∂m))) :
    ∃ l : ℕ → ℕ, ∀ f : C(X,ℝ), Tendsto (fun n => av T n f (T^[l n] x)) atTop
      (𝓝 (∫ u, f u ∂m)) := by
  have pick (n : ℕ) : ∃ k : ℕ, ∀ i ∈ range n,
      dist (av T n (d i) y) (av T n (d i) (T^[k] x)) < 1 / ((n:ℝ)+1) := by
    let U := ⋂ i ∈ range n, {w | dist (av T n (d i) y) (av T n (d i) w) < 1 / ((n:ℝ)+1)}
    have hop : IsOpen U := isOpen_biInter_finset fun i _ =>
      isOpen_lt (continuous_const.dist (av_cts hT n (d i))) continuous_const
    have hy' : y ∈ U :=
      Set.mem_iInter₂.mpr fun i _ => by rw [Set.mem_ofPred_eq,dist_self]; positivity
    obtain ⟨_,hw,k,rfl⟩ := mem_closure_iff.mp hy U hop hy'
    exact ⟨k,Set.mem_iInter₂.mp hw⟩
  choose l hl using pick
  have hd' (i : ℕ) : Tendsto (fun n => av T n (d i) (T^[l n] x)) atTop
      (𝓝 (∫ u, d i u ∂m)) := by
    apply (ht i).congr_dist
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [eventually_gt_atTop i] with n hn
    exact (hl n i (mem_range.mpr hn)).le
  refine ⟨l,fun f => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨i,hi⟩ := hd.exists_dist_lt f (show 0 < ε/3 by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (hd' i) (ε/3) (by positivity)] with n hn
  refine lt_of_le_of_lt (dist_triangle4 _ (av T n (d i) (T^[l n] x)) (∫ u, d i u ∂m) _) ?_
  have h₁ := av_dist T n f (d i) (T^[l n] x)
  have h₂ := integral_dist (m := m) (d i) f
  rw [dist_comm (d i) f] at h₂
  linarith

end Averages

variable {Z : Type*} [TopologicalSpace Z]

private def pairShift (S : Z ≃ₜ Z) (w : Symbolic × Z) := (symbolicShift w.1,S w.2)

private lemma pair_iterate (S : Z ≃ₜ Z) (n : ℕ) (x : Symbolic) (z : Z) :
    (pairShift S)^[n] (x,z) = (symbolicShift^[n] x, S^[n] z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    rfl

private lemma pair_symbolic (A : Set ℕ) (S : Z ≃ₜ Z) (n : ℕ) (z : Z) :
    (pairShift S)^[n] (symbolicOrbit A 0,z) = (symbolicOrbit A n, S^[n] z) := by
  rw [pair_iterate]
  have h : symbolicShift^[n] (symbolicOrbit A 0) = symbolicOrbit A n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,symbolic_next]
  rw [h]

variable [CompactSpace Z]

private lemma point_lift (A : Set ℕ) (S : Z ≃ₜ Z)
    (hd : ∀ P ∈ closure (Set.range (fun n : ℕ => (S : Z → Z)^[n])), Function.Surjective P)
    (x : Symbolic) (hx : x ∈ closure (Set.range (symbolicOrbit A))) (v : Z) :
    ∃ z : Z, (x,v) ∈ closure (Set.range (fun k => (pairShift S)^[k] (symbolicOrbit A 0,z))) := by
  let W := Set.range (fun n : ℕ => (symbolicOrbit A n, (S : Z → Z)^[n]))
  have hsub : closure (Set.range (symbolicOrbit A)) ⊆ Prod.fst '' closure W := by
    apply closure_minimal _ ((isClosed_closure (s := W)).isCompact.image continuous_fst).isClosed
    rintro _ ⟨n,rfl⟩
    exact ⟨_,subset_closure ⟨n,rfl⟩,rfl⟩
  obtain ⟨⟨x',P⟩,hp,rfl⟩ := hsub hx
  have hm : Set.MapsTo Prod.snd W (Set.range (fun n : ℕ => (S : Z → Z)^[n])) := by
    rintro _ ⟨n,rfl⟩
    exact ⟨n,rfl⟩
  obtain ⟨z,hz⟩ := hd P (hm.closure continuous_snd hp) v
  let E (q : Symbolic × (Z → Z)) := (q.1,q.2 z)
  have he : Set.MapsTo E W (Set.range (fun k => (pairShift S)^[k] (symbolicOrbit A 0,z))) := by
    rintro _ ⟨n,rfl⟩
    exact ⟨n,pair_symbolic A S n z⟩
  have hc : Continuous E := continuous_fst.prodMk ((continuous_apply z).comp continuous_snd)
  exact ⟨z,by rw [← hz]; exact he.closure hc hp⟩

variable [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [TopologicalSpace.MetrizableSpace Z]

/-- A common initial point in the factor and intervals of increasing
length along which the original orbit is generic for the graph measure. -/
theorem graph_generic (A : Set ℕ) (μ : Measure Symbolic) [IsProbabilityMeasure μ]
    (he : Ergodic symbolicShift μ)
    (hs : ∀ᵐ y ∂μ, y ∈ closure (Set.range (symbolicOrbit A)))
    (S : Z ≃ₜ Z) (p : Symbolic → Z) (hp : Measurable p)
    (hcomm : ∀ᵐ y ∂μ, p (symbolicShift y) = S (p y))
    (hd : ∀ P ∈ closure (Set.range (fun n : ℕ => (S : Z → Z)^[n])), Function.Surjective P) :
    ∃ (z : Z) (l r : ℕ → ℕ), Tendsto (fun N => r N - l N) atTop atTop ∧
      ∀ f : Symbolic × Z → ℝ, Continuous f →
        Tendsto (fun N => (∑ n ∈ Ioc (l N) (r N), f (symbolicOrbit A n, S^[n] z)) /
          ((Ioc (l N) (r N)).card : ℝ)) atTop
          (𝓝 (∫ x, f x ∂(μ.map (fun x => (x,p x))))) := by
  let G (x : Symbolic) := (x,p x)
  have hm : Measurable G := measurable_id.prodMk hp
  have : IsProbabilityMeasure (μ.map G) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  obtain ⟨d,hdense⟩ := TopologicalSpace.exists_dense_seq C(Symbolic × Z,ℝ)
  have htest (i : ℕ) : ∀ᵐ y ∂μ,
      Tendsto (fun n : ℕ => birkhoffSum symbolicShift (d i ∘ G) n (symbolicShift y) / (n:ℝ))
        atTop (𝓝 (∫ x, d i x ∂(μ.map G))) := by
    rw [integral_map hm.aemeasurable (d i).continuous.aestronglyMeasurable]
    have hi : Integrable (d i) (μ.map G) :=
      (d i).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact he.toMeasurePreserving.quasiMeasurePreserving.ae
      (Generic.pointwise he ((d i).continuous.measurable.comp hm) (hi.comp_measurable hm))
  have horbit (n : ℕ) : ∀ᵐ x ∂μ, p (symbolicShift (symbolicShift^[n] x)) =
      S (p (symbolicShift^[n] x)) :=
    (he.toMeasurePreserving.iterate n).quasiMeasurePreserving.ae hcomm
  obtain ⟨y,hy,ht,hc⟩ := (hs.and ((ae_all_iff.mpr htest).and (ae_all_iff.mpr horbit))).exists
  have heq (n : ℕ) : G (symbolicShift^[n] y) = (pairShift S)^[n] (G y) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
      exact Prod.ext rfl (hc n)
  have hg (i : ℕ) : Tendsto (fun n => av (pairShift S) n (d i) (G y)) atTop
      (𝓝 (∫ x, d i x ∂(μ.map G))) := by
    refine (ht i).congr' (.of_forall fun n => ?_)
    unfold birkhoffSum av
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [Function.comp_apply,← Function.iterate_succ_apply,heq,Function.iterate_succ_apply]
  obtain ⟨z,hz⟩ := point_lift A S hd y hy (p y)
  have hT : Continuous (pairShift S) := by unfold pairShift; fun_prop
  obtain ⟨l,hl⟩ := shadow hT hz hdense hg
  refine ⟨z,l,fun n => l n + n,by simp; exact tendsto_id,fun f hf => ?_⟩
  refine (hl ⟨f,hf⟩).congr' (.of_forall fun n => ?_)
  dsimp only
  unfold av
  rw [Nat.card_Ioc,Nat.add_sub_cancel_left]
  congr 1
  refine Finset.sum_bij (fun j _ => l n + (j+1)) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_Ioc,mem_range] at *
    omega
  · intros
    omega
  · intro j hj
    rw [mem_Ioc] at hj
    refine ⟨j - l n - 1, mem_range.mpr ?_, ?_⟩ <;> omega
  · intro j _
    rw [← Function.iterate_succ_apply,← Function.iterate_add_apply,Nat.add_comm (j+1),
      pair_symbolic]
    rfl

end
end BLMS.FactorOrbit

namespace BLMS.FactorOrbit
open Filter MeasureTheory Topology Finset Endpoint
open scoped Classical ENNReal
noncomputable section

private lemma clock_size (l r a : ℕ) (ha : 0 < a) :
    r - l ≤ (r/a - l/a)*a + a ∧ (r/a - l/a)*a ≤ r-l+a := by
  rw [Nat.mul_sub_right_distrib]
  have h₁ := Nat.div_mul_le_self l a
  have h₂ := Nat.div_mul_le_self r a
  have h₃ := Nat.lt_div_mul_add (a := l) ha
  have h₄ := Nat.lt_div_mul_add (a := r) ha
  omega

private lemma clock_length (l r : ℕ → ℕ) (a : ℕ) (ha : 0 < a)
    (hlen : Tendsto (fun N => r N - l N) atTop atTop) :
    Tendsto (fun N => r N / a - l N / a) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [hlen.eventually (eventually_ge_atTop (k*a+a))] with N hN
  have h := hN.trans (clock_size _ _ _ ha).1
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right h) ha

/-- Dividing both endpoints by a introduces a uniformly bounded error
in the cardinality, independent of the left endpoint. -/
private lemma clock_ratio (l r : ℕ → ℕ) (a : ℕ) (ha : 0 < a)
    (hlen : Tendsto (fun N => r N - l N) atTop atTop) :
    Tendsto (fun N => ((Ioc (l N) (r N)).card : ℝ) /
      ((Ioc (l N/a) (r N/a)).card : ℝ)) atTop (𝓝 (a:ℝ)) := by
  simp only [Nat.card_Ioc]
  have ht : Tendsto (fun N => ((r N / a - l N / a : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (clock_length l r a ha hlen)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (eventually_gt_atTop (0:ℝ)),
    (ht.const_div_atTop a).eventually_lt_const hε] with N hN hε'
  let p : ℝ := ((r N - l N : ℕ) : ℝ)
  let q : ℝ := ((r N / a - l N / a : ℕ) : ℝ)
  have h₁ : p ≤ q*a + a := by unfold p q; exact_mod_cast (clock_size (l N) (r N) a ha).1
  have h₂ : q*a ≤ p + a := by unfold p q; exact_mod_cast (clock_size (l N) (r N) a ha).2
  change dist (p / q) a < ε
  refine lt_of_le_of_lt ?_ hε'
  rw [Real.dist_eq,abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add,div_le_iff₀ hN,add_mul,div_mul_cancel₀ _ hN.ne']
    linarith
  · rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hN]
    linarith

private lemma clock_sum (A : Set ℕ) (l r a : ℕ) (ha : 0 < a) (g : ℕ → ℝ) :
    (∑ n ∈ Ioc l r, if symbolicOrbit A n ∈ clock a then g n else 0) =
      ∑ j ∈ Ioc (l/a) (r/a), g (a*j) := by
  simp only [Joining.orbit_clock A ha]
  rw [← sum_filter]
  symm
  refine sum_bij (fun j _ => a*j) ?_ ?_ ?_ (by intros; rfl)
  · intro n hn
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,dvd_mul_right _ _⟩
    · rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul ha).mp h₁
    · rw [mul_comm]; exact (Nat.le_div_iff_mul_le ha).mp h₂
  · exact fun _ _ _ _ h => Nat.mul_left_cancel ha h
  · intro j hj
    obtain ⟨hj',n,rfl⟩ := mem_filter.mp hj
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hj'
    refine ⟨n,mem_Ioc.mpr ⟨?_,?_⟩,rfl⟩
    · exact (Nat.div_lt_iff_lt_mul ha).mpr (by rwa [mul_comm])
    · exact (Nat.le_div_iff_mul_le ha).mpr (by rwa [mul_comm])

/-- A clopen clock selects the multiples of a. Joint genericity therefore
passes to every speed and then to the factor by projection. -/
theorem clock_generic {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [CompactSpace Z] [SecondCountableTopology Z]
    [TopologicalSpace.MetrizableSpace Z] {A : Set ℕ} {μ : Measure Symbolic}
    [IsProbabilityMeasure μ] {p : Symbolic → Z} (hp : Measurable p)
    (S : Z ≃ₜ Z) (z : Z) (l r : ℕ → ℕ) (hlen : Tendsto (fun N => r N - l N) atTop atTop)
    (hgen : ∀ f : Symbolic × Z → ℝ, Continuous f →
      Tendsto (fun N => (∑ n ∈ Ioc (l N) (r N), f (symbolicOrbit A n, S^[n] z)) /
        ((Ioc (l N) (r N)).card : ℝ)) atTop (𝓝 (∫ x, f x ∂(μ.map (fun x => (x,p x)))))) :
    ∃ l r : ℕ → ℕ → ℕ,
      (∀ a : ℕ, 0 < a → Tendsto (fun N => r a N - l a N) atTop atTop) ∧
      (∀ a : ℕ, 0 < a → ∀ f : Symbolic × Z → ℝ, Continuous f →
        Tendsto (fun N => (∑ n ∈ Ioc (l a N) (r a N),
          f (symbolicOrbit A (a*n), S^[a*n] z)) /
          ((Ioc (l a N) (r a N)).card:ℝ)) atTop
          (𝓝 (∫ x, f x ∂(((a:ℝ≥0∞) • μ.restrict (clock a)).map (fun x => (x,p x)))))) ∧
      (∀ a : ℕ, 0 < a → ∀ f : Z → ℝ, Continuous f →
        Tendsto (fun N => (∑ n ∈ Ioc (l a N) (r a N), f (S^[a*n] z)) /
          ((Ioc (l a N) (r a N)).card:ℝ)) atTop
          (𝓝 (∫ x, f x ∂(((a:ℝ≥0∞) • μ.restrict (clock a)).map p)))) := by
  let φ : Symbolic → Symbolic × Z := fun x => (x,p x)
  have hφ : Measurable φ := measurable_id.prodMk hp
  have joint (a : ℕ) (ha : 0 < a) (f : Symbolic × Z → ℝ) (hf : Continuous f) :
      Tendsto (fun N => (∑ n ∈ Ioc (l N/a) (r N/a),
        f (symbolicOrbit A (a*n), S^[a*n] z)) /
        ((Ioc (l N/a) (r N/a)).card : ℝ)) atTop
        (𝓝 (∫ x, f x ∂(((a:ℝ≥0∞) • μ.restrict (clock a)).map φ))) := by
    let C : Set (Symbolic × Z) := Prod.fst ⁻¹' clock a
    have hC : IsClopen C := (clock_clopen a).preimage continuous_fst
    have hm : MeasurableSet C := (clock_clopen a).isClosed.measurableSet.preimage measurable_fst
    have hi : (∫ x, f x ∂(((a:ℝ≥0∞) • μ.restrict (clock a)).map φ)) =
        (a:ℝ) * (∫ x, C.indicator f x ∂(μ.map φ)) := by
      rw [integral_indicator hm,Measure.restrict_map hφ hm,
        Measure.map_smul _ hφ.aemeasurable,integral_smul_measure,
        ENNReal.toReal_natCast,smul_eq_mul]
      rfl
    rw [hi]
    have ht := (clock_ratio l r a ha hlen).mul (hgen _ (hC.continuous_indicator hf))
    refine ht.congr' ?_
    filter_upwards [hlen.eventually (eventually_gt_atTop (0:ℕ))] with N hN
    let g := fun n : ℕ => f (symbolicOrbit A n, S^[n] z)
    have he (n : ℕ) : C.indicator f (symbolicOrbit A n, S^[n] z) =
        if symbolicOrbit A n ∈ clock a then g n else 0 := by
      simp only [Set.indicator_apply,C,Set.mem_preimage,g]
    simp_rw [he]
    rw [clock_sum A _ _ a ha g]
    have hn : ((Ioc (l N) (r N)).card : ℝ) ≠ 0 := by
      rw [Nat.card_Ioc]
      positivity
    rw [div_mul_div_comm, mul_comm _ (((Ioc (l N) (r N)).card):ℝ),mul_div_mul_left _ _ hn]
  refine ⟨fun a N => l N/a, fun a N => r N/a, fun a ha => clock_length l r a ha hlen,
    joint,?_⟩
  intro a ha f hf
  have h := joint a ha (fun x => f x.2) (hf.comp continuous_snd)
  let ν := (a:ℝ≥0∞) • μ.restrict (clock a)
  have he : (∫ x, f x.2 ∂(ν.map φ)) = ∫ x, f x ∂(ν.map p) := by
    rw [integral_map (f := fun x : Symbolic × Z => f x.2) hφ.aemeasurable
        (hf.measurable.comp measurable_snd).aestronglyMeasurable,
      integral_map hp.aemeasurable hf.measurable.aestronglyMeasurable]
  rw [he] at h
  exact h

end
end BLMS.FactorOrbit


/-!
# Actions on a cyclic component and on the graph of a factor map

An almost everywhere equivariant measurable factor map intertwines all
positive iterates. The corresponding graph measure is therefore invariant
under the product transformation raised to the component period.
-/

namespace BLMS.Joining
open MeasureTheory Endpoint Weighted.HostKra
open scoped ENNReal
noncomputable section

/-- A measure-preserving iterate of a homeomorphism generates a
two-sided action with the prescribed nonnegative iterates. -/
theorem action_at_speed {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {m : Measure X} (F : X ≃ₜ X) (a : ℕ) (hp : MeasurePreserving F^[a] m m) :
    ∃ U : Action m, ∀ (n : ℕ) (x : X), U.op n x = F^[a*n] x := by
  let op (n : ℤ) := (F ^ ((a:ℤ)*n)).toMeasurableEquiv
  have hnat (n : ℕ) (x : X) : op n x = F^[a*n] x := by
    have he (k : ℕ) : (F ^ k) x = F^[k] x := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ',Homeomorph.mul_apply,ih,Function.iterate_succ_apply']
    change (F ^ ((a:ℤ)*n)) x = _
    rw [← Nat.cast_mul,zpow_natCast,he]
  have hpres (k : ℤ) : MeasurePreserving (op k) m m := by
    have hpos (n : ℕ) : MeasurePreserving (op n) m m := by
      rw [show ⇑(op n) = F^[a*n] from funext (hnat n), Function.iterate_mul]
      exact hp.iterate n
    obtain ⟨n,rfl | rfl⟩ := Int.eq_nat_or_neg k
    · exact hpos n
    · have heq : op (-(n:ℤ)) = (op n).symm := by
        unfold op
        rw [mul_neg,zpow_neg]
        rfl
      rw [heq]
      exact MeasurePreserving.symm _ (hpos n)
  refine ⟨⟨op,hpres,?_,?_⟩,hnat⟩
  · intro x
    change (F ^ ((a:ℤ)*0)) x = x
    rw [mul_zero,zpow_zero]
    rfl
  · intro n k x
    change (F ^ ((a:ℤ)*(n+k))) x = (F ^ ((a:ℤ)*n)) ((F ^ ((a:ℤ)*k)) x)
    rw [mul_add,zpow_add,Homeomorph.mul_apply]

private lemma invariant_image {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {F : X → X} {G : Y → Y} {p : X → Y}
    (hf : MeasurePreserving F μ μ) (hg : Measurable G) (hp : Measurable p)
    (heq : ∀ᵐ x ∂μ, p (F x) = G (p x)) :
    MeasurePreserving G (μ.map p) (μ.map p) := by
  refine ⟨hg,?_⟩
  rw [Measure.map_map hg hp, Measure.map_congr (show G ∘ p =ᵐ[μ] p ∘ F from
    heq.mono fun _ h => h.symm), ← Measure.map_map hp hf.measurable, hf.map_eq]

private lemma probability_image {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {p : X → Y} (hp : Measurable p) :
    IsProbabilityMeasure (μ.map p) :=
  ⟨by rw [Measure.map_apply hp MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩


variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {μ : Measure Symbolic} [IsProbabilityMeasure μ] {A₀ : Set ℕ}

omit [MeasurableSpace Z] [BorelSpace Z] [IsProbabilityMeasure μ] in
theorem graph_iterates {p : Symbolic → Z} {S : Z ≃ₜ Z}
    (he : Ergodic symbolicShift μ)
    (heq : ∀ᵐ x ∂μ, p (symbolicShift x) = S (p x)) (n : ℕ) :
    ∀ᵐ x ∂μ, p (symbolicShift^[n] x) = S^[n] (p x) := by
  induction n with
  | zero => exact ae_of_all _ fun _ => rfl
  | succ n ih =>
    have hf := (he.toMeasurePreserving.iterate n).quasiMeasurePreserving.ae heq
    filter_upwards [ih,hf] with x hx hy
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',hy,hx]

omit [MeasurableSpace Z] [BorelSpace Z] in
lemma graph_product_iterate (S : Z ≃ₜ Z) (n : ℕ) (y : Symbolic × Z) :
    (symbolicShift.prodCongr S)^[n] y = (symbolicShift^[n] y.1,S^[n] y.2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',Function.iterate_succ_apply']
    rfl

/-- Four compatible actions on the original system, its cyclic
component, the factor, and the graph over the cyclic component. -/
theorem graph_actions
    (he : Ergodic symbolicShift μ)
    (hs : ∀ᵐ z ∂μ, ∀ k : ℕ, z ∈ closure (Set.range fun n => symbolicOrbit A₀ (n+k)))
    (p : Symbolic → Z) (hp : Measurable p) (S : Z ≃ₜ Z)
    (heq : ∀ᵐ x ∂μ, p (symbolicShift x) = S (p x)) (a : ℕ) (ha : 0 < a) :
    let m := (a:ℝ≥0∞) • μ.restrict (clock a)
    let g := m.map (fun x => (x,p x))
    IsProbabilityMeasure m ∧ IsProbabilityMeasure g ∧ IsProbabilityMeasure (μ.map p) ∧
    MeasurePreserving S (μ.map p) (μ.map p) ∧
    ∃ (T : Action μ) (U : Action m) (V : Action (μ.map p)) (B : Action g),
      (∀ (n : ℕ) x, T.op n x = symbolicShift^[n] x) ∧
      (∀ (n : ℕ) x, U.op n x = symbolicShift^[a*n] x) ∧
      (∀ (n : ℕ) z, V.op n z = S^[n] z) ∧
      (∀ (n : ℕ) y, B.op n y = (symbolicShift^[a*n] y.1,S^[a*n] y.2)) ∧
      (∀ (n : ℕ) x, U.op n x = T.op ((a:ℤ)*n) x) ∧
      Ergodic (U.op 1) m ∧
      (∀ n : ℕ, ∀ᵐ x ∂m, (U.op n x,p (U.op n x)) = B.op n (x,p x)) := by
  intro m g
  let σ : ProbabilityMeasure Symbolic := ⟨μ,inferInstance⟩
  have hm : IsProbabilityMeasure m := by
    constructor
    change ((a:ℝ≥0∞) • μ.restrict (clock a)) Set.univ = 1
    rw [smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
    exact clock_mass (μ:=σ) he.toMeasurePreserving hs ha
  have hUe : Ergodic symbolicShift^[a] m := clock_ergodic (μ:=σ) he hs ha
  have hp' : Measurable (fun x => (x,p x)) := measurable_id.prodMk hp
  have hg : IsProbabilityMeasure g := probability_image hp'
  have hv := invariant_image he.toMeasurePreserving S.measurable hp heq
  have hw (n : ℕ) : ∀ᵐ x ∂m, p (symbolicShift^[n] x) = S^[n] (p x) :=
    Measure.ae_smul_measure (ae_restrict_of_ae (graph_iterates he heq n)) _
  have hb : MeasurePreserving (symbolicShift.prodCongr S)^[a] g g := by
    refine invariant_image hUe.toMeasurePreserving
      ((symbolicShift.prodCongr S).measurable.iterate _) hp' ?_
    filter_upwards [hw a] with x hx
    rw [graph_product_iterate]
    exact Prod.ext rfl hx
  obtain ⟨T,hT⟩ := action_at_speed symbolicShift 1 he.toMeasurePreserving
  obtain ⟨U,hU⟩ := action_at_speed symbolicShift a hUe.toMeasurePreserving
  obtain ⟨V,hV⟩ := action_at_speed S 1 hv
  obtain ⟨B,hB⟩ := action_at_speed (symbolicShift.prodCongr S) a hb
  simp only [one_mul] at hT hV
  refine ⟨hm,hg,probability_image hp,hv,T,U,V,B,hT,hU,hV,?_,?_,?_,?_⟩
  · intro n y
    rw [hB,graph_product_iterate]
  · intro n x
    rw [← Nat.cast_mul,hU,hT]
  · have heU : ⇑(U.op 1) = symbolicShift^[a] := by
      funext x
      simpa only [Nat.cast_one,mul_one] using hU 1 x
    rw [heU]
    exact hUe
  · intro n
    filter_upwards [hw (a*n)] with x hx
    rw [hU,hB,graph_product_iterate]
    exact Prod.ext rfl hx

end
end BLMS.Joining





/-! # Integrals on the distinguished coordinate -/
namespace BLMS.Joining
open Filter Finset MeasureTheory Topology Endpoint Weighted.HostKra FactorOrbit
open scoped Classical ENNReal
noncomputable section

theorem pair_density {X : Type*} [MeasurableSpace X] {μ ρ : Measure X}
    [IsProbabilityMeasure μ] [IsFiniteMeasure ρ] {w : X → ℝ} (hw : MemLp w 2 μ)
    {F : Set X} (hf : ∀ D : Set X, MeasurableSet D →
      ρ.real (F ∩ D) = ∫ x, w x * D.indicator (fun _ => (1:ℝ)) x ∂μ)
    (g : X → ℝ) :
    (∫ x, w x * g x ∂μ) = ∫ x, g x ∂(ρ.restrict F) := by
  let m := ρ.restrict F
  have hi (D : Set X) (hD : MeasurableSet D) : m.real D = ∫ x in D, w x ∂μ := by
    have he : (fun x => w x * D.indicator (fun _ => (1:ℝ)) x) = D.indicator w := by
      ext x
      by_cases hx : x ∈ D <;> simp [hx]
    rw [← integral_indicator hD, ← he, ← hf D hD]
    simp only [measureReal_def,m,Measure.restrict_apply hD,Set.inter_comm D F]
  have hac : m ≪ μ := by
    intro D hD
    let E := toMeasurable μ D
    have he : μ E = 0 := (measure_toMeasurable D).trans hD
    have hz := hi E (measurableSet_toMeasurable μ D)
    rw [Measure.restrict_eq_zero.mpr he,integral_zero_measure] at hz
    exact measure_mono_null (subset_toMeasurable μ D)
      ((ENNReal.toReal_eq_zero_iff _).mp hz |>.resolve_right (measure_ne_top m E))
  have he : w =ᵐ[μ] fun x => (m.rnDeriv μ x).toReal := by
    apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ => (hw.integrable (by norm_num)).integrableOn)
      (fun _ _ _ => Measure.integrable_toReal_rnDeriv.integrableOn)
    intro D hD _
    rw [Measure.setIntegral_toReal_rnDeriv hac,hi D hD]
  have h := integral_withDensity_eq_integral_toReal_smul
    (m.measurable_rnDeriv μ) (m.rnDeriv_lt_top μ) g
  rw [Measure.withDensity_rnDeriv_eq _ _ hac] at h
  refine Eq.trans ?_ h.symm
  apply integral_congr_ae
  filter_upwards [he] with x hx
  simp only [hx,smul_eq_mul]

variable {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    {μ : ProbabilityMeasure Symbolic} {ν : Measure Z} [IsProbabilityMeasure ν]
    {p : Symbolic → Z} {J : ProbabilityMeasure Space}
    {a : ℕ} {D : Finset ℕ} {U : ℕ → Set Symbolic} {F : Set Symbolic}
    {ξ : Measure (ℕ → Z)}

theorem pair_factor (hp : MeasurePreserving p (μ : Measure Symbolic) ν)
    (hac : ∀ i : ℕ, 0 < i → ξ.map (fun y => y i) ≪ ν)
    (hJ : (J : Measure Space) = kernelJoin (fiberKernel (μ : Measure Symbolic) p) ξ)
    (ha : 0 < a) (hD : ∀ i ∈ D, a < i)
    (hU : ∀ i, IsClopen (U i)) (hF : IsClopen F)
    (v : Z → ℝ) (hv : Measurable v) :
    (∫ x, v (p x) ∂((anchor J a D U).restrict F)) =
      ∫ y, weight (μ : Measure Symbolic) p a D U F y * v (y a) ∂ξ := by
  have hu (i) := (hU i).isClosed.measurableSet
  have hf := hF.isClosed.measurableSet
  have hm := (weight_measurable (μ : Measure Symbolic) p a D hu hf).ennreal_ofReal
  rw [← integral_map hp.measurable.aemeasurable hv.aestronglyMeasurable,
      anchor_push hp hac hJ ha hD hu hf,
      integral_map (measurable_pi_apply a).aemeasurable hv.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hm
        (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (weight_mem (μ : Measure Symbolic) p a D U F y).1]

end
end BLMS.Joining


/-! # A sufficient characteristic factor -/
namespace BLMS.Joining
open Filter Finset MeasureTheory Topology Endpoint Weighted.HostKra FactorOrbit
open scoped Classical ENNReal
noncomputable section

lemma observation_unit (E : Set Symbolic) (hE : IsClopen E) :
    Approx.UnitFun (fun x => observation E hE x) := by
  refine ⟨(observation E hE).meas, fun x => ?_⟩
  simp only [observation,Set.indicator]
  split <;> simp

lemma observation_cont (E : Set Symbolic) (hE : IsClopen E) :
    Continuous (fun x => observation E hE x) :=
  hE.continuous_indicator continuous_const

variable {Z : Type} [MeasurableSpace Z]

lemma prob_unit (μ : Measure Symbolic) [IsProbabilityMeasure μ] (p : Symbolic → Z)
    (E : Set Symbolic) (hE : IsClopen E) : Approx.UnitFun (probOf μ p E) :=
  ⟨probOf_measurable μ p hE.isClosed.measurableSet, probOf_mem μ p E⟩

def conditionalObs (μ : Measure Symbolic) [IsProbabilityMeasure μ] {p : Symbolic → Z}
    (hp : Measurable p) (E : Set Symbolic) (hE : IsClopen E) : Obs Symbolic :=
  ⟨fun x => probOf μ p E (p x), (prob_unit μ p E hE).meas.comp hp,
    fun x => (prob_unit μ p E hE).abs_le (p x)⟩

/-- Nullity at order k of the indicator minus its conditional expectation. -/
def Characteristic (μ : Measure Symbolic) [IsProbabilityMeasure μ] {p : Symbolic → Z}
    (hp : Measurable p) (k : ℕ) : Prop :=
  ∀ T : Action μ, (∀ (n : ℕ) x, T.op n x = symbolicShift^[n] x) →
    ∀ E : Set Symbolic, ∀ hE : IsClopen E,
      seminorm T k (Approx.residual hp (observation_unit E hE) (prob_unit μ p E hE)) = 0

/-- The factor input used below. The last two conditions concern
pointwise limits of translations and two-parameter orbit closures. -/
def FactorInput (μ : Measure Symbolic) [IsProbabilityMeasure μ] (k : ℕ) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : MeasurableSpace Y) (_ : BorelSpace Y)
    (_ : CompactSpace Y) (_ : SecondCountableTopology Y) (_ : TopologicalSpace.MetrizableSpace Y)
    (_ : StandardBorelSpace Y) (S : Y ≃ₜ Y) (p : Symbolic → Y) (hp : Measurable p),
      (∀ᵐ x ∂μ, p (symbolicShift x) = S (p x)) ∧
      Characteristic μ hp k ∧
      (∀ P ∈ closure (Set.range (fun n : ℕ => (S : Y → Y)^[n])), Function.Surjective P) ∧
      (∀ z, FactorOrbit.UniqueOrbits S z)

variable [TopologicalSpace Z] [BorelSpace Z] [StandardBorelSpace Z]
    {μ : ProbabilityMeasure Symbolic} {ν : Measure Z} [IsProbabilityMeasure ν]
    {p : Symbolic → Z} {J : ProbabilityMeasure Space} {S : Z ≃ₜ Z}
    {a k : ℕ} {D : Finset ℕ} {U : ℕ → Set Symbolic} {F : Set Symbolic}
    {ξ : Measure (ℕ → Z)}

/-- Comparison with the product of the conditional expectations,
including the exact weight of the initial cylinder. -/
theorem conditional_comparison (A : Set ℕ)
    (he : Ergodic symbolicShift (μ : Measure Symbolic))
    (hp : MeasurePreserving p (μ : Measure Symbolic) ν)
    (hcomm : ∀ᵐ x ∂(μ : Measure Symbolic), p (symbolicShift x) = S (p x))
    (hc : Characteristic (μ : Measure Symbolic) hp.measurable k)
    (hac : ∀ i : ℕ, 0 < i → ξ.map (fun y => y i) ≪ ν)
    (hJ : (J : Measure Space) = kernelJoin (fiberKernel (μ : Measure Symbolic) p) ξ)
    (hm : Marginals J μ) (ha : 0 < a) (hD : ∀ i ∈ D, a < i) (hk : D.card + 1 ≤ k)
    (hU : ∀ i, IsClopen (U i)) (hF : IsClopen F) (hpos : 0 < anchor J a D U F)
    (l r : ℕ → ℕ) (hlen : Tendsto (fun N => r N - l N) atTop atTop) :
    let h := probOf (μ : Measure Symbolic) p F
    let u := fun i => probOf (μ : Measure Symbolic) p (U i)
    0 < (∫ y, FactorOrbit.box a D h u y ∂(projected a D ξ)) ∧
      Tendsto (fun N => observed A J a D U F l r N - Approx.avg (l N) (r N)
        (Approx.weighted S (c a D) (projected a D ξ) (FactorOrbit.box a D h u)
          (visiting A a F) (coeff a D u))) atTop (𝓝 0) := by
  intro h u
  have hh : Approx.UnitFun h := prob_unit _ _ F hF
  have hu (i) : Approx.UnitFun (u i) := prob_unit _ _ _ (hU i)
  have hpair := pair_factor hp hac hJ ha hD hU hF
  constructor
  · rw [box_integral hD hh hu]
    have hh' := hpair (fun _ => 1) measurable_const
    simp only [mul_one,integral_const,smul_eq_mul,measureReal_def,
      Measure.restrict_apply_univ,weight] at hh'
    exact (ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)).trans_eq hh'
  obtain ⟨T,w,hT,hw,hint,hr⟩ := replace_observed A hm he.toMeasurePreserving
    a ha D hD U hU F l r hlen
  let g (i : ℕ) := conditionalObs (μ : Measure Symbolic) hp.measurable (U i) (hU i)
  have hz (i : ℕ) (_ : i ∈ D) :
      seminorm T (D.card+1) (halfDiff (observation (U i) (hU i)) (g i)) = 0 := by
    apply seminorm_null_of_le T hk
    refine seminorm_null_smul T k _ _ (1/2) ?_ (hc T hT (U i) (hU i))
    intro x
    simp only [halfDiff,g,conditionalObs,Approx.residual]
    ring
  have eq (N : ℕ) : testedMean T l r D (fun i => ((i-a:ℕ):ℤ)) g (visiting A a F) w N =
      Approx.avg (l N) (r N) (Approx.weighted S (c a D) (projected a D ξ)
        (FactorOrbit.box a D h u) (visiting A a F) (coeff a D u)) := by
    unfold testedMean Approx.avg
    congr 1
    refine sum_congr rfl fun n _ => ?_
    let v (z : Z) := ∏ i ∈ D, u i (S^[(i-a)*n] z)
    have hv : Measurable v :=
      D.measurable_prod (fun i _ => (hu i).meas.comp (S.measurable.iterate _))
    rw [weighted_integral hD hh hu S.measurable]
    apply congrArg (visiting A a F n * ·)
    refine Eq.trans ?_ (hpair v hv)
    refine Eq.trans ?_ (pair_density hw hint fun x => v (p x))
    apply integral_congr_ae
    have hhx : ∀ᵐ x ∂(μ : Measure Symbolic), ∀ i ∈ D,
        p (symbolicShift^[(i-a)*n] x) = S^[(i-a)*n] (p x) :=
      D.eventually_all.mpr fun i _ => graph_iterates he hcomm _
    filter_upwards [hhx] with x hx
    apply congrArg (w x * ·)
    refine prod_congr rfl fun i hi => ?_
    rw [← Nat.cast_mul,hT]
    exact congrArg (u i) (hx i hi)
  simp_rw [← eq]
  exact hr g hz

end
end BLMS.Joining

namespace Weighted.HostKra
open Filter MeasureTheory Finset
open scoped Topology InnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A function with zero second seminorm is orthogonal to every periodic
observable. Its averages along multiples of the period tend to zero,
while their pairings with the periodic observable remain constant. -/
theorem orthogonal_periodic (T : Action μ) (v : ℕ) (hv : 0 < v) (f : Obs X)
    (hf : seminorm T 2 f = 0) (g : Obs X)
    (hg : ∀ (n : ℕ), ∀ᵐ x ∂μ, g (T.op ((v:ℤ)*n) x) = g x) :
    (∫ x, g x * f x ∂μ) = 0 := by
  let A := natMean T (fun _ => 0) id {()} (fun _ => (v:ℤ)) (fun _ => f) (fun _ => 1)
  have hA : Tendsto A atTop (𝓝 0) := by
    refine weighted_null_Ioc T (fun _ => 0) id (by simp only [Nat.sub_zero]; exact tendsto_id)
      _ _ (fun _ _ => by exact_mod_cast hv.ne') (fun _ _ _ _ _ => Subsingleton.elim ..)
      _ _ (fun n => by simp) () (by simp) (by simpa using hf)
  have ht : Tendsto (fun N => ⟪vec μ g,A N⟫_ℝ) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => vec μ g) atTop (𝓝 (vec μ g)) := tendsto_const_nhds
    simpa only [inner_zero_right] using hc.inner hA
  have hpair (n : ℕ) :
      (∫ x, g x * f (T.op ((v:ℤ)*n) x) ∂μ) = ∫ x, g x * f x ∂μ := by
    refine Eq.trans ?_ ((T.preserve ((v:ℤ)*n)).integral_comp' (fun x => g x * f x))
    apply integral_congr_ae
    filter_upwards [hg n] with x hx
    simp only [hx]
  apply tendsto_nhds_unique _ ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  simp only [A,natMean,id_eq,real_inner_smul_right,inner_sum,one_smul,vec_inner,
    row,prod_singleton,hpair,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
  rw [inv_mul_cancel_left₀ (by positivity)]

end Weighted.HostKra

/-!
# Periodic clocks belong to every characteristic factor of order at least two

Testing the residual against the sign of the clock gives its L¹ norm.
The test is periodic on the support of the symbolic measure.
-/
namespace BLMS.Joining
open MeasureTheory Filter Topology Endpoint Weighted.HostKra
open scoped Classical
noncomputable section

variable {Z : Type} [MeasurableSpace Z] {A : Set ℕ} {μ : ProbabilityMeasure Symbolic}
    {p : Symbolic → Z} {k : ℕ}

theorem clock_factor (he : Ergodic symbolicShift (μ : Measure Symbolic))
    (hs : ∀ᵐ x ∂(μ : Measure Symbolic), ∀ j : ℕ,
      x ∈ closure (Set.range fun n => symbolicOrbit A (n+j)))
    (hp : Measurable p) (hc : Characteristic (μ : Measure Symbolic) hp (k+2))
    (v : ℕ) (hv : 0 < v) :
    ∃ B : Set Z, MeasurableSet B ∧ clock v =ᵐ[(μ : Measure Symbolic)] p ⁻¹' B := by
  obtain ⟨T,hT⟩ := action_exists μ he.toMeasurePreserving
  have hE := clock_clopen v
  let h := probOf (μ : Measure Symbolic) p (clock v)
  let f := Approx.residual hp (observation_unit _ hE) (prob_unit (μ : Measure Symbolic) p _ hE)
  have hf : seminorm T 2 f = 0 :=
    seminorm_null_of_le T (show 2 ≤ k+2 by omega) f (hc T hT _ hE)
  let g : Obs Symbolic :=
    ⟨fun x => 2 * observation _ hE x - 1,
      (measurable_const.mul (observation _ hE).meas).sub measurable_const,
      fun x => by simp only [observation,Set.indicator]; split <;> norm_num⟩
  have hg (n : ℕ) : ∀ᵐ x ∂(μ : Measure Symbolic), g (T.op ((v:ℤ)*n) x) = g x := by
    have hcont : Continuous (fun x => g x) :=
      (continuous_const.mul (observation_cont _ hE)).sub continuous_const
    have hclosed : IsClosed {x | g (symbolicShift^[v*n] x) = g x} :=
      isClosed_eq (hcont.comp (symbolicShift.continuous.iterate _)) hcont
    have hsub : Set.range (symbolicOrbit A) ⊆ {x | g (symbolicShift^[v*n] x) = g x} := by
      rintro _ ⟨m,rfl⟩
      simp only [Set.mem_ofPred_eq,g,observation,Set.indicator,orbit_iterate,orbit_clock A hv,
        Nat.dvd_add_left (dvd_mul_right v n)]
    filter_upwards [hs] with x hx
    rw [← Nat.cast_mul,hT]
    exact closure_minimal hsub hclosed (hx 0)
  have hint := orthogonal_periodic T v hv f hf g hg
  have hid (x) : g x * f x = |f x| := by
    obtain ⟨h₀,h₁⟩ := (prob_unit (μ : Measure Symbolic) p _ hE).bound (p x)
    by_cases hx : x ∈ clock v
    · simp only [f,g,Approx.residual,observation,Set.indicator_of_mem hx]
      rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
      ring
    · simp only [f,g,Approx.residual,observation,Set.indicator_of_notMem hx]
      rw [abs_of_nonpos (sub_nonpos.mpr h₀)]
      ring
  simp_rw [hid] at hint
  have hi : Integrable f.val (μ : Measure Symbolic) :=
    Integrable.of_bound f.meas.aestronglyMeasurable 1
      (.of_forall fun x => by rw [Real.norm_eq_abs]; exact f.bound x)
  have hzero := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg (f x)) hi.abs).mp hint
  refine ⟨{z | h z = 1}, measurableSet_eq_fun (prob_unit _ p _ hE).meas measurable_const,?_⟩
  filter_upwards [hzero] with x hx
  have hfx := abs_eq_zero.mp (show |f x| = 0 from hx)
  change x ∈ clock v ↔ h (p x) = 1
  by_cases hmem : x ∈ clock v
  · simp only [f, Approx.residual, observation, Set.indicator_of_mem hmem] at hfx
    exact iff_of_true hmem (sub_eq_zero.mp hfx).symm
  · simp only [f, Approx.residual, observation, Set.indicator_of_notMem hmem] at hfx
    exact iff_of_false hmem (by rw [show h (p x) = 0 from (sub_eq_zero.mp hfx).symm]; norm_num)
end
end BLMS.Joining


/-! # From the characteristic factor to all simultaneous returns -/
namespace BLMS.Joining
open Filter Finset MeasureTheory Topology Endpoint Weighted.HostKra FactorOrbit
open scoped Classical ENNReal
noncomputable section

variable {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [CompactSpace Z] [SecondCountableTopology Z] [TopologicalSpace.MetrizableSpace Z]
    [StandardBorelSpace Z]
    {μ : ProbabilityMeasure Symbolic} {A : Set ℕ} {J : ProbabilityMeasure Space}
    {p : Symbolic → Z} {S : Z ≃ₜ Z} {k : ℕ}

/-- The factor law and graph point can be used for all choices of F. -/
theorem models_at_speed
    (he : Ergodic symbolicShift (μ : Measure Symbolic))
    (hs : ∀ᵐ x ∂(μ : Measure Symbolic), ∀ j : ℕ,
      x ∈ closure (Set.range fun n => symbolicOrbit A (n+j)))
    (hp : Measurable p)
    (hcomm : ∀ᵐ x ∂(μ : Measure Symbolic), p (symbolicShift x) = S (p x))
    (hc : Characteristic (μ : Measure Symbolic) hp (k+2))
    (z : Z) (hu : FactorOrbit.UniqueOrbits S z)
    (ξ : Measure (ℕ → Z)) [IsProbabilityMeasure ξ]
    (hi : MeasurePreserving (fun y v => S^[v] (y v)) ξ ξ)
    (hgen : ∀ f : (ℕ → Z) → ℝ, Continuous f →
      Tendsto (fun M => (∑ j ∈ range M, f (fun v => S^[v*j] z)) / (M:ℝ))
        atTop (𝓝 (∫ y, f y ∂ξ)))
    (hξ : ∀ v : ℕ, 0 < v → ξ.map (fun y => y v) =
      ((v:ℝ≥0∞) • (μ : Measure Symbolic).restrict (clock v)).map p)
    (hJ : (J : Measure Space) = kernelJoin (fiberKernel (μ : Measure Symbolic) p) ξ)
    (hm : Marginals J μ) (a : ℕ) (ha : 0 < a)
    (l r : ℕ → ℕ) (hlen : Tendsto (fun N => r N - l N) atTop atTop)
    (hjoint : ∀ f : Symbolic × Z → ℝ, Continuous f →
        Tendsto (fun N => (∑ n ∈ Ioc (l N) (r N),
          f (symbolicOrbit A (a*n), S^[a*n] z)) /
          ((Ioc (l N) (r N)).card:ℝ)) atTop
          (𝓝 (∫ x, f x ∂(((a:ℝ≥0∞) • (μ : Measure Symbolic).restrict (clock a)).map (fun x => (x,p x)))))) :
    HasModels A J a k := by
  intro D U hsize hD hU
  refine ⟨l,r,hlen,?_⟩
  intro F hF hpos
  let m := (a:ℝ≥0∞) • (μ : Measure Symbolic).restrict (clock a)
  let γ := m.map (fun x => (x,p x))
  let ν := (μ : Measure Symbolic).map p
  obtain ⟨hm',hγ,hν,hS,T,W,V,B,hT,hW,hV,hB,hop,heW,hgraph⟩ :=
    graph_actions he hs p hp S hcomm a ha
  let : IsProbabilityMeasure m := hm'
  let : IsProbabilityMeasure γ := hγ
  let : IsProbabilityMeasure ν := hν
  have hmap : MeasurePreserving p (μ : Measure Symbolic) ν := ⟨hp,rfl⟩
  have hdom := kernel_marginal_le p hmap hξ
  have hac := kernel_marginal_ac p hmap hξ
  obtain ⟨hpj,hξg,hξi⟩ := projection a D ha S S.measurable z hdom hi hgen
  obtain ⟨hpG,hcompare⟩ := conditional_comparison A he hmap hcomm hc hac hJ hm ha hD
    (by omega) hU hF hpos l r hlen
  let x := (symbolicOrbit A 0,z)
  let f (y : Symbolic × Z) := observation F hF y.1
  have hf : Approx.UnitFun f := (observation_unit F hF).comp measurable_fst
  have hh := prob_unit (μ : Measure Symbolic) p F hF
  have hms : m ≤ (a:ℝ≥0∞) • (μ : Measure Symbolic) := by
    unfold m
    rw [← Measure.restrict_smul]
    exact Measure.restrict_le_self
  have hzero := seminorm_null_transfer T W a ha hop hms heW (by omega : 2 ≤ k+2)
    _ (hc T hT F hF)
  have hmgraph : MeasurePreserving (fun x => (x,p x)) m γ :=
    ⟨measurable_id.prodMk hp,rfl⟩
  have hz : seminorm B (D.card+1) (Approx.residual measurable_snd hf hh) = 0 := by
    apply seminorm_null_of_le B (show D.card+1 ≤ k+2 by omega)
    exact (seminorm_map W B _ hmgraph hgraph (k+2)
      (Approx.residual hp (observation_unit F hF) hh)
      (Approx.residual measurable_snd hf hh) (ae_of_all _ fun _ => rfl)).symm.trans hzero
  have ht (n : ℕ) : Continuous (B.op n) := by
    rw [show ⇑(B.op n) = fun y => (symbolicShift^[a*n] y.1,S^[a*n] y.2) from funext (hB n)]
    exact ((symbolicShift.continuous.iterate _).comp continuous_fst).prodMk
      ((S.continuous.iterate _).comp continuous_snd)
  have hd : γ.map Prod.snd ≤ (co a D 0:ℝ≥0∞) • ν := by
    unfold γ
    rw [Measure.map_map measurable_snd hmgraph.measurable, co_zero]
    exact (hξ a ha).symm.trans_le (hdom a ha)
  let u (i : ℕ) := probOf (μ : Measure Symbolic) p (U i)
  refine Approx.product_of_generic_factor (g := coeff a D u) hS S.continuous S.injective
    hpj a ha (c a D) (c_pos a D hD) z (hu a D ha hD) hξg hξi hh
    (fun i => prob_unit _ _ _ (hU _)) (fun _ => rfl) hpG l r hlen
    B ht V hV x ?_ Prod.snd continuous_snd ?_ hd hf
    ((observation_cont F hF).comp continuous_fst) hz _ ?_
  · intro d hd'
    simpa only [x,hB,orbit_iterate,zero_add] using hjoint d hd'
  · intro n
    rw [hB]
  · have eq : (fun n : ℕ => f (B.op n x)) = visiting A a F := by
      funext n
      rw [hB]
      simp only [f,x,observation,Set.indicator,visiting]
    rw [eq]
    exact hcompare

end
end BLMS.Joining

/-!
# Arbitrary row weights in Proposition 2.1

A weight is evaluated on a sample. The auxiliary statements allow any
continuous function into [0,1] in each row. The final estimate uses the
normalization on the sum of the row bounds.
-/
namespace BLMS.Weights
open MeasureTheory Finset Filter Topology
open scoped Classical
noncomputable section

def Valid (L : ℕ) (w : ℕ → Sample → ℝ) : Prop :=
  ∀ f ∈ Icc 1 L, Continuous (w f) ∧ ∀ x, 0 ≤ w f x ∧ w f x ≤ 1

def Score (L : ℕ) (w : ℕ → Sample → ℝ) (K : ℕ → Sample) : ℝ :=
  ∑ f ∈ Icc 1 L, w f (K f)

def Expect (μ : ProbabilityMeasure Sample) (L : ℕ) (w : ℕ → Sample → ℝ) (u : ℕ) : ℝ :=
  ∑ f ∈ Icc 1 L, ∫ x, w f (dilate u x) ∂(μ : Measure Sample)

def Attains (A : Set ℕ) (L : ℕ) (w : ℕ → Sample → ℝ) (r : ℝ) : Prop :=
  ∃ (Q : ℕ) (v : ℕ → ℝ), 0 < Q ∧ r*Q ≤ ∑ i ∈ range Q, v i ∧
    ∀ t : ℕ, ∃ K : ℕ → Sample, Reads A L t K ∧ v (t%Q) ≤ Score L w K

def Supports (A : Set ℕ) (μ : ProbabilityMeasure Sample) : Prop :=
  ∀ L : ℕ, 0 < L → ∀ w : ℕ → Sample → ℝ, Valid L w →
    ∀ u : ℕ, 0 < u → ∀ r : ℝ, r < Expect μ L w u → Attains A L w r

def FiniteModels (A : Set ℕ) (δ : ℝ) : Prop :=
  ∀ L : ℕ, 0 < L → ∀ ε : ℝ, 0 < ε → ∃ μ : ProbabilityMeasure Sample,
    (∀ n : ℕ, 0 < n → n ≤ L → |(μ : Measure Sample).real (hit n) - δ| ≤ ε) ∧
    ∀ K : ℕ, 0 < K → K ≤ L → ∀ w : ℕ → Sample → ℝ, Valid K w →
      ∀ u : ℕ, 0 < u → u ≤ L → ∀ r : ℝ, r + ε < Expect μ K w u → Attains A K w r

def LineLaws (A : Set ℕ) (δ : ℝ) : Prop :=
  ∀ L M : ℕ, 0 < L → 0 < M → ∀ ε : ℝ, 0 < ε →
    ∃ (Q : ℕ) (β : ℕ → ℕ → ProbabilityMeasure Sample), 0 < Q ∧
      (∀ b : ℕ, 0 < b → b ≤ M → ∀ d : ℕ, 0 < d → d ≤ L →
        |(∑ t ∈ range Q, (β b t : Measure Sample).real (hit d)) / Q - δ| ≤ ε) ∧
      ∀ K u : ℕ, 0 < u → u*K ≤ L → ∀ w : ℕ → Sample → ℝ, Valid K w →
        ∀ b : ℕ, 0 < b → b ≤ M → ∀ t : ℕ, ∃ Y : ℕ → Sample,
          Reads A L t Y ∧
          (∑ f ∈ Icc 1 K, ∫ x, w f (dilate u x) ∂(β (b*(u*f)) (t%Q) : Measure Sample))
            ≤ Score K w (Rows.restrict u Y)

end
end BLMS.Weights

/-!
# Simultaneous realisation of arbitrary row scores

Average whole joinings over the ergodic components. For each row its
marginal depends periodically on the shift. The total score is therefore
the sum of the prescribed row expectations, without any periodicity
assumption on the joint distribution.
-/
namespace BLMS.Weights
open MeasureTheory Finset Filter Topology Endpoint
open scoped Classical
noncomputable section

private lemma map_row_mixture {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hp : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (P : ι → ProbabilityMeasure Joining.Space)
    (L b t : ℕ) :
    (Mix.prob hp hs P).map (Joining.row L b t) =
    Mix.prob hp hs (fun i => (P i).map (Joining.row L b t)) := by
  apply ProbabilityMeasure.toMeasure_injective
  ext E hE
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (Joining.row_meas L b t) hE]
  simp only [Mix.toMeasure_prob, sum_apply, smul_apply, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (Joining.row_meas L b t) hE]

private lemma realise_rows {A : Set ℕ} {L K u b t : ℕ}
    (J : ProbabilityMeasure Joining.Space) (hK : u*K ≤ L)
    {w : ℕ → Sample → ℝ} (hw : Valid K w)
    (hr : ∀ᵐ y ∂(J : Measure Joining.Space),
      Nonempty (ReturnData A L t (Joining.array L b t y))) :
    ∃ Y : ℕ → Sample, Reads A L t Y ∧
      (∑ f ∈ Icc 1 K, ∫ x, w f (dilate u x) ∂(J.map (Joining.row L (b*(u*f)) t) : Measure Sample))
        ≤ Score K w (Rows.restrict u Y) := by
  let p (f : ℕ) (y : Joining.Space) := w f (dilate u (Joining.row L (b*(u*f)) t y))
  have hc (f) (hf : f ∈ Icc 1 K) : Continuous (fun x => w f (dilate u x)) :=
    (hw f hf).1.comp (dilate_continuous u)
  have hi (f) (hf : f ∈ Icc 1 K) : Integrable (p f) (J : Measure Joining.Space) := by
    have hm : Measurable (p f) := (hc f hf).measurable.comp (Joining.row_meas _ _ _)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun y => ?_)
    have h := (hw f hf).2 (dilate u (Joining.row L (b*(u*f)) t y))
    rw [Real.norm_of_nonneg (show 0 ≤ p f y from h.1)]
    exact h.2
  obtain ⟨y,⟨data⟩,hle⟩ := realise_mean (J : Measure Joining.Space)
    (integrable_finsetSum (Icc 1 K) hi) _ hr
  refine ⟨Joining.array L b t y, data.reads, ?_⟩
  calc
    _ = ∑ f ∈ Icc 1 K, ∫ z, p f z ∂(J : Measure Joining.Space) := by
      refine sum_congr rfl fun f hf => ?_
      rw [ProbabilityMeasure.toMeasure_map, integral_map (Joining.row_meas _ _ _).aemeasurable
        (hc f hf).measurable.aestronglyMeasurable]
    _ = ∫ z, ∑ f ∈ Icc 1 K, p f z ∂(J : Measure Joining.Space) :=
      (integral_finsetSum _ hi).symm
    _ ≤ ∑ f ∈ Icc 1 K, p f y := hle
    _ = _ := by
      refine sum_congr rfl fun f hf => ?_
      have hu : u*f ≤ L := (Nat.mul_le_mul_left _ (mem_Icc.mp hf).2).trans hK
      simp only [p,Rows.restrict,Joining.array,ite_eq_left hu]

theorem lines (h : JoiningHyp) {A : Set ℕ} {δ : ℝ}
    (hδ : Tendsto (Endpoint.windows A) atTop (𝓝 δ)) : LineLaws A δ := by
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
  choose P hP hshift hr using fun j => h A (μ j) (hμ j).1 (hμ j).2 L hL
  let J' := Mix.prob hp hs P
  let γ (b t : ℕ) := J'.map (Joining.row L b t)
  refine ⟨Mix.period L M,γ,Mix.period_pos L M,?_,?_⟩
  · intro b hb hbM a ha haL
    let i : C := (⟨b,mem_Icc.mpr ⟨hb,hbM⟩⟩,⟨a,mem_Icc.mpr ⟨ha,haL⟩⟩)
    refine le_trans ?_ (hm i).le
    apply le_of_eq
    congr 2
    have hrow (j : J) (t : ℕ) := Joining.marginal (hP j) L b a t hb ha haL
    unfold γ J'
    simp only [map_row_mixture,Mix.mass,hrow]
    rw [sum_comm,sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum, mul_div_assoc]
  · intro K u hu hK W hW b hb hbM t
    have hR : ∀ᵐ y ∂(J' : Measure Joining.Space), Nonempty (ReturnData A L t (Joining.array L b t y)) :=
      Mix.ae hp hs P _ (fun j => hr j b hb t)
    obtain ⟨Y,hY,hscore⟩ := realise_rows J' hK hW hR
    refine ⟨Y,hY,le_trans (le_of_eq ?_) hscore⟩
    refine sum_congr rfl fun f hf => ?_
    have huf : 0 < u*f := Nat.mul_pos hu (mem_Icc.mp hf).1
    have huf' : u*f ≤ L := (Nat.mul_le_mul_left _ (mem_Icc.mp hf).2).trans hK
    have eq : γ (b*(u*f)) (t % Mix.period L M) = γ (b*(u*f)) t := by
      unfold γ J'
      rw [map_row_mixture, map_row_mixture]
      congr 1
      funext j
      exact Mix.period_reduce (fun t => (P j).map (Joining.row L (b*(u*f)) t)) hb hbM huf huf'
        (Joining.periodic (hshift j) (Joining.support (hP j) (hμ j).2) L _ (by positivity)) t
    rw [eq]

end
end BLMS.Weights

namespace BLMS.Weights
open MeasureTheory Filter Finset Topology
open scoped Classical ENNReal
noncomputable section

private lemma mixture_integral {D : Finset ℕ} (hD : D.Nonempty)
    (μ : ℕ → ProbabilityMeasure Sample) {g : Sample → ℝ} (hg : Continuous g) :
    (∫ x, g x ∂(Average.mixture hD μ : Measure Sample)) =
      Average.mean D (fun b => ∫ x, g x ∂(μ b : Measure Sample)) := by
  have hi : ∀ b ∈ D, Integrable g (μ b : Measure Sample) :=
    fun _ _ => hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ x, g x ∂((D.card : ℝ≥0∞)⁻¹ • ∑ b ∈ D, (μ b : Measure Sample))) = _
  unfold Average.mean
  rw [integral_smul_measure, integral_finsetSum_measure hi, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul,div_eq_inv_mul]

private lemma scaled_reads {A : Set ℕ} {L K u t : ℕ} {Y : ℕ → Sample}
    (hu : 0 < u) (hku : u*K ≤ L) (hy : Reads A L t Y) :
    Reads A K t (Rows.restrict u Y) := by
  obtain ⟨B,hB,hp,hr⟩ := Rows.reads hu hy
  have hle : K ≤ L/u := (Nat.le_div_iff_mul_le hu).mpr (by rwa [mul_comm])
  exact ⟨B,hB,hp,fun x hx y hy hxy f hf => hr x hx y hy hxy f (hf.trans hle)⟩

/-- Average over a finite set of scales and a full period of shifts.
The row indexed by f after dilation u is the original row indexed by uf. -/
theorem finite_of_lines {A : Set ℕ} {δ : ℝ} (h : LineLaws A δ) : FiniteModels A δ := by
  intro L hL ε he
  let η : ℝ := ε / L
  have hη : 0 < η := by unfold η; positivity
  have hLL : L ≤ L*L := Nat.le_mul_of_pos_left _ hL
  obtain ⟨D,U,hD,hp,hU,hu,hin⟩ := folner (Icc 1 (L*L)) (fun _ h => (mem_Icc.mp h).1)
    (1+η) (by linarith)
  have hdu : D ⊆ U := fun b hb => by
    simpa only [mul_one] using hin 1 (mem_Icc.mpr ⟨le_rfl,hL.trans_le hLL⟩) b hb
  let M := U.max' hU
  have hM : 0 < M := hp _ (U.max'_mem hU)
  obtain ⟨Q,β,hQ,hm,hr⟩ := h (L*L) M (by positivity) hM ε he
  have hq : (range Q).Nonempty := ⟨0,mem_range.mpr hQ⟩
  let ν (b : ℕ) := Average.mixture hq (β b)
  let μ := Average.mixture hU ν
  refine ⟨μ,?_,?_⟩
  · intro n hn hnl
    unfold μ
    rw [Average.mass]
    refine Average.near hU _ fun b hb => ?_
    unfold ν
    rw [Average.mass]
    unfold Average.mean
    rw [card_range]
    exact hm b (hp b hb) (U.le_max' b hb) n hn (hnl.trans hLL)
  intro K _ hKL w hw u hu' hul r hbound
  let p (f b t : ℕ) := ∫ x, w f (dilate u x) ∂(β (b*(u*f)) t : Measure Sample)
  let v (t : ℕ) := Average.mean D (fun b => ∑ f ∈ Icc 1 K, p f b t)
  have hku := Nat.mul_le_mul hul hKL
  refine ⟨Q,v,hQ,?_,?_⟩
  · have cmp : ∀ f ∈ Icc 1 K, (∫ x, w f (dilate u x) ∂(μ : Measure Sample)) ≤
        Average.mean (range Q) (fun t => Average.mean D (fun b => p f b t)) + η := by
      intro f hf
      let g (x : Sample) := w f (dilate u x)
      have hg : Continuous g := (hw f hf).1.comp (dilate_continuous _)
      have hnn (b : ℕ) : 0 ≤ (∫ x, g x ∂(ν b : Measure Sample)) :=
        integral_nonneg fun x => ((hw f hf).2 _).1
      have hub (b : ℕ) : (∫ x, g x ∂(ν b : Measure Sample)) ≤ 1 := by
        have hi : Integrable g (ν b : Measure Sample) :=
          hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        simpa only [integral_const,probReal_univ,one_smul] using integral_mono hi
          (integrable_const (1:ℝ)) (fun x => ((hw f hf).2 (dilate u x)).2)
      have hpos : 0 < u*f := Nat.mul_pos hu' (mem_Icc.mp hf).1
      have hle : u*f ≤ L*L := (Nat.mul_le_mul_left u (mem_Icc.mp hf).2).trans hku
      have aux := Average.compare hD hu hpos (hin _ (mem_Icc.mpr ⟨hpos,hle⟩))
        (fun b => ∫ x, g x ∂(ν b : Measure Sample)) hnn hub
      rw [mixture_integral hU ν hg, ← Average.commute D (range Q) (p f)]
      simpa only [ν,mixture_integral hq _ hg,p,g] using aux
    have ev : Expect μ K w u ≤ Average.mean (range Q) v + (K : ℝ)*η := by
      refine (sum_le_sum cmp).trans ?_
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
      rw [Average.interchange (Icc 1 K) (range Q) (fun f t => Average.mean D (fun b => p f b t))]
      simp_rw [Average.interchange (Icc 1 K) D (fun f b => p f b _)]
      exact le_rfl
    have small : (K:ℝ)*η ≤ ε := by
      calc
        _ ≤ (L:ℝ)*η := mul_le_mul_of_nonneg_right (by exact_mod_cast hKL) hη.le
        _ = _ := by unfold η; field_simp
    have hv : r ≤ Average.mean (range Q) v := by linarith only [hbound,ev,small]
    unfold Average.mean at hv
    rw [card_range,le_div_iff₀ (by positivity)] at hv
    exact hv
  · intro t
    obtain ⟨b,hb,hbt⟩ := Average.pick hD (fun b => ∑ f ∈ Icc 1 K, p f b (t%Q))
    obtain ⟨Y,hY,hy⟩ := hr K u hu' hku w hw b (hp _ (hdu hb)) (U.le_max' _ (hdu hb)) t
    exact ⟨Rows.restrict u Y,scaled_reads hu' hku hY,hbt.trans hy⟩

end
end BLMS.Weights

namespace BLMS.Weights
open Filter MeasureTheory Finset Topology
open scoped Classical
noncomputable section

lemma expect_cont {L : ℕ} {w : ℕ → Sample → ℝ} (hw : Valid L w) (u : ℕ) :
    Continuous (fun μ => Expect μ L w u) := by
  refine continuous_finsetSum _ fun f hf => ?_
  exact ProbabilityMeasure.continuous_integral_of_compactSpace
    (⟨fun x => w f (dilate u x), (hw f hf).1.comp (dilate_continuous u)⟩ : C(Sample, ℝ))

private lemma closed (A : Set ℕ) : IsClosed {μ | Supports A μ} := by
  refine isClosed_iff_frequently.mpr fun μ hμ L hL w hw u hu r hr => ?_
  have h : ∀ᶠ ν in 𝓝 μ, r < Expect ν L w u :=
    (expect_cont hw u).continuousAt.eventually (lt_mem_nhds hr)
  obtain ⟨ν,hν,h'⟩ := (hμ.and_eventually h).exists
  exact hν L hL w hw u hu r h'

private lemma midpoint (A : Set ℕ) : ∀ μ, Supports A μ → ∀ ν, Supports A ν →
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
  intro L hL w hw u hu r hr
  have he : Expect σ L w u = (Expect μ L w u + Expect ν L w u)/2 := by
    unfold Expect
    rw [← sum_add_distrib, Finset.sum_div]
    refine sum_congr rfl fun f hf => ?_
    exact avg _ ((hw f hf).1.comp (dilate_continuous u))
  by_cases hm : r < Expect μ L w u
  · exact hμ L hL w hw u hu r hm
  · exact hν L hL w hw u hu r (by linarith only [hm,he,hr])

private lemma stable (A : Set ℕ) : ∀ μ, Supports A μ → ∀ u : ℕ, 0 < u →
    ∃ ν, Supports A ν ∧ MeasurePreserving (dilate u) (μ : Measure Sample) (ν : Measure Sample) := by
  intro μ hμ u hu
  let ν := μ.map (dilate u)
  have hmap : MeasurePreserving (dilate u) (μ : Measure Sample) (ν : Measure Sample) :=
    ⟨(dilate_continuous u).measurable, (ProbabilityMeasure.toMeasure_map μ).symm⟩
  refine ⟨ν,?_,hmap⟩
  intro L hL w hw v hv r hr
  have he : Expect ν L w v = Expect μ L w (u*v) := by
    have eq : dilate v ∘ dilate u = dilate (u*v) := by
      ext s n
      simp only [Function.comp_apply,dilate,mul_assoc]
    refine sum_congr rfl fun f hf => ?_
    rw [← hmap.map_eq, integral_map hmap.measurable.aemeasurable
      (show Continuous (fun x => w f (dilate v x)) from
        (hw f hf).1.comp (dilate_continuous v)).aestronglyMeasurable]
    rw [← eq]
    rfl
  exact hμ L hL w hw (u*v) (Nat.mul_pos hu hv) r (hr.trans_eq he)

private lemma allowed (A : Set ℕ) (δ : ℝ) (h : FiniteModels A δ) :
    Allowed {μ | Supports A μ} δ := by
  let e (k : ℕ) : ℝ := 1 / ((k:ℝ)+1)
  choose μ hm hs using fun k : ℕ => h (k+1) (by omega) (e k) (by unfold e; positivity)
  obtain ⟨ν,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq μ
  have he : Tendsto (fun k => e (φ k)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  intro ε hε N
  refine ⟨ν,?_,fun n hn _ => ?_⟩
  · intro L hL w hw u hu r hr
    have hL' := hφ.tendsto_atTop.eventually (eventually_ge_atTop (max u L))
    have hex := ((expect_cont hw u).tendsto ν).comp ht
    obtain ⟨k,hk,hlt⟩ := (hL'.and ((he.const_add r).eventually_lt hex
      (show r + 0 < Expect ν L w u by simpa using hr))).exists
    exact hs (φ k) L hL (by omega) w hw u hu (by omega) r hlt
  · have hc : Continuous (fun ρ : ProbabilityMeasure Sample =>
        (ρ : Measure Sample).real (hit n)) := by
      let g : C(Sample, ℝ) := ⟨(hit n).indicator 1,
        (hit_clopen n).continuous_indicator continuous_const⟩
      refine (ProbabilityMeasure.continuous_integral_of_compactSpace g).congr ?_
      intro ρ
      exact integral_indicator_one (hit_clopen n).isOpen.measurableSet
    refine le_trans ?_ hε.le
    apply le_of_tendsto_of_tendsto (((hc.tendsto ν).comp ht).sub_const δ).abs he
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop n)] with k hk
    exact hm (φ k) n hn (hk.trans (Nat.le_succ _))

/-- A single invariant law suffices for all finite families of continuous
row weights, with the prescribed marginal at each positive coordinate. -/
theorem law (A : Set ℕ) (δ : ℝ) (h : FiniteModels A δ) :
    ∃ μ : ProbabilityMeasure Sample, Supports A μ ∧
      (∀ n : ℕ, 0 < n → (μ : Measure Sample).real (hit n) = δ) ∧
      ∀ u : ℕ, 0 < u → MeasurePreserving (dilate u) (μ : Measure Sample) μ :=
  limit_law _ δ (closed A) (midpoint A) (stable A) (allowed A δ h)

end
end BLMS.Weights

namespace BLMS.Weights
open MeasureTheory Finset
open scoped Classical
noncomputable section

/-- At least ρQ/4 of the residue classes have realizations of weight
at least ρ/2, where ρ is the expected total weight. -/
theorem many {A : Set ℕ} {μ : ProbabilityMeasure Sample} (hs : Supports A μ)
    (L : ℕ) (hL : 0 < L) (w : ℕ → Sample → ℝ) (hw : Valid L w)
    (hscore : ∀ Y, Score L w Y ≤ 1) (hpos : 0 < Expect μ L w 1) :
    Many (Expect μ L w 1 / 4) (fun t => ∃ K : ℕ → Sample, Reads A L t K ∧
      Expect μ L w 1 / 2 ≤ Score L w K) := by
  let ρ := Expect μ L w 1
  have hp : 0 < ρ := hpos
  obtain ⟨Q,v,hQ,hsum,hr⟩ := hs L hL w hw 1 one_pos (3*ρ/4)
    (show 3*ρ/4 < ρ by linarith)
  let S := (range Q).filter (fun i => ρ/2 ≤ v i)
  refine ⟨Q,hQ,S,filter_subset _ _,?_,?_⟩
  · have hub (i : ℕ) (hi : i ∈ range Q) : v i ≤ 1 := by
      obtain ⟨K,_,hk⟩ := hr i
      rw [Nat.mod_eq_of_lt (mem_range.mp hi)] at hk
      exact hk.trans (hscore K)
    have hbound : ∑ i ∈ range Q, v i ≤ (Q:ℝ)*(ρ/2) + (S.card:ℝ) := by
      calc
        _ ≤ ∑ i ∈ range Q, (ρ/2 + if ρ/2 ≤ v i then 1 else 0) := by
          refine sum_le_sum fun i hi => ?_
          split_ifs with h
          · exact (hub i hi).trans (le_add_of_nonneg_left (by positivity))
          · simpa using le_of_not_ge h
        _ = _ := by
          rw [sum_add_distrib, ← Finset.sum_filter, sum_const, sum_const,
            card_range, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    change ρ / 4 * Q ≤ (S.card:ℝ)
    linarith only [hsum,hbound]
  · intro t ht
    obtain ⟨K,hK,hk⟩ := hr t
    exact ⟨K,hK,(mem_filter.mp ht).2.trans hk⟩

end
end BLMS.Weights

namespace BLMS
open MeasureTheory Finset
open scoped Classical
noncomputable section

namespace Weights

/-- A binary colouring of the positive coordinates 1 through f. -/
abbrev Row (f : ℕ) := ↥(Icc 1 f) → Bool

def initialRow (f : ℕ) (x : Sample) : Row f := fun i => x i.val

/-- For a nonnegative weight this is its supremum norm. -/
def rowMax {f : ℕ} (w : Row f → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty w

private lemma le_rowMax {f : ℕ} (w : Row f → ℝ) (x : Row f) : w x ≤ rowMax w :=
  Finset.le_sup' w (mem_univ x)

private lemma normalized {L : ℕ} {w : (f : ℕ) → Row f → ℝ}
    (hw : ∀ f ∈ Icc 1 L, ∀ y, 0 ≤ w f y)
    (hn : (∑ f ∈ Icc 1 L, rowMax (w f)) ≤ 1) :
    Valid L (fun f x => w f (initialRow f x)) ∧
      ∀ Y, Score L (fun f x => w f (initialRow f x)) Y ≤ 1 := by
  have hmax (f : ℕ) (hf : f ∈ Icc 1 L) : 0 ≤ rowMax (w f) :=
    (hw f hf (fun _ => false)).trans (le_rowMax (w f) _)
  constructor
  · intro f hf
    have hc : Continuous (initialRow f) := continuous_pi fun i => continuous_apply i.val
    refine ⟨(continuous_of_discreteTopology (f := w f)).comp hc,fun x => ⟨hw f hf _,?_⟩⟩
    exact (le_rowMax (w f) _).trans ((single_le_sum hmax hf).trans hn)
  · exact fun Y => (sum_le_sum (fun f _ => le_rowMax (w f) (initialRow f (Y f)))).trans hn

/-- A single law works for every length and every family of normalized
nonnegative weights. -/
theorem weighted_realizations {A : Set ℕ} {μ : ProbabilityMeasure Sample}
    (hs : Supports A μ) (L : ℕ) (w : (f : ℕ) → Row f → ℝ)
    (hw : ∀ f ∈ Icc 1 L, ∀ y, 0 ≤ w f y)
    (hn : (∑ f ∈ Icc 1 L, rowMax (w f)) ≤ 1) :
    let ρ := ∑ f ∈ Icc 1 L, ∫ x, w f (initialRow f x) ∂(μ : Measure Sample)
    0 < ρ → Many (ρ/4) (fun t => ∃ K : ℕ → Sample,
      Reads A L t K ∧ ρ/2 ≤ ∑ f ∈ Icc 1 L, w f (initialRow f (K f))) := by
  intro ρ hρ
  have hL : 0 < L := by
    by_contra! h
    have h0 : L = 0 := by omega
    simp [ρ,h0] at hρ
  let W (f : ℕ) (x : Sample) := w f (initialRow f x)
  have heq : Expect μ L W 1 = ρ := by
    simp only [Expect,W,show dilate 1 = id by ext; simp [dilate],id_eq,ρ]
  obtain ⟨hv,hb⟩ := normalized hw hn
  have hm := many hs L hL W hv hb (heq.symm ▸ hρ)
  rw [heq] at hm
  exact hm

end Weights

/-- Density assertion of Proposition 2.1, conditional on the joining
hypothesis. The law is independent of the row bound and the weights. -/
theorem proposition_2_1_density (h : JoiningHyp) (A : Set ℕ) :
    ∃ μ : ProbabilityMeasure Sample,
      (∀ u : ℕ, 0 < u → MeasurePreserving (dilate u) (μ : Measure Sample) μ) ∧
      (∀ d : ℕ, 0 < d → (μ : Measure Sample).real (hit d) = banachLogDensity A) ∧
      ∀ (L : ℕ) (w : (f : ℕ) → Weights.Row f → ℝ),
        (∀ f ∈ Icc 1 L, ∀ y, 0 ≤ w f y) →
        (∑ f ∈ Icc 1 L, Weights.rowMax (w f)) ≤ 1 →
        let ρ := ∑ f ∈ Icc 1 L, ∫ x, w f (Weights.initialRow f x) ∂(μ : Measure Sample)
        0 < ρ → Many (ρ/4) (fun t => ∃ K : ℕ → Sample,
          Reads A L t K ∧ ρ/2 ≤ ∑ f ∈ Icc 1 L, w f (Weights.initialRow f (K f))) := by
  obtain ⟨μ,hs,hm,hd⟩ := Weights.law A (banachLogDensity A)
    (Weights.finite_of_lines (Weights.lines h (hasDensity_banachLogDensity A)))
  exact ⟨μ,hd,hm,Weights.weighted_realizations hs⟩

end
end BLMS


namespace BLMS.Colour
open MeasureTheory

/-- One infinite set realizes every entry in every prescribed row. -/
def Realises {k : ℕ} (χ : ℕ → Fin k) (L : ℕ) (K : ℕ → ℕ → Fin k) : Prop :=
  ∃ B : Set ℕ, B.Infinite ∧ (∀ x ∈ B, 0 < x) ∧
    ∀ x ∈ B, ∀ y ∈ B, y < x → ∀ f d : ℕ, 0 < d → d ≤ f → f ≤ L →
      χ (d*x+(f-d)*y) = K f d

/-- The distribution of row f at scale b is the law at scale bf. -/
def Rows {k : ℕ} (χ : ℕ → Fin k) (L : ℕ) : Prop :=
  ∃ (β : ℕ → ProbabilityMeasure (ℕ → Fin k))
    (P : ℕ → ProbabilityMeasure (ℕ → ℕ → Fin k)), ∀ b : ℕ, 0 < b →
      (∀ᵐ K ∂(P b : Measure (ℕ → ℕ → Fin k)), Realises χ L K) ∧
      ∀ f : ℕ, 0 < f → f ≤ L → (P b).map (fun K => K f) = β (b*f)

end BLMS.Colour

namespace BLMS.Colour
open MeasureTheory Filter Finset Topology
noncomputable section

/-- Realisability depends on finitely many coordinates of the array. -/
theorem realises_clopen {k : ℕ} (χ : ℕ → Fin k) (L : ℕ) :
    IsClopen {K : ℕ → ℕ → Fin k | Realises χ L K} := by
  let F := ℕ → ℕ → Fin k
  let π : F → Fin (L+1) → Fin (L+1) → Fin k := fun K f d => K f d
  have hc : Continuous π := by unfold π; fun_prop
  let S := {K : F | Realises χ L K}
  have he : S = π ⁻¹' (π '' S) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image π S) ?_
    rintro K ⟨H,⟨B,hB,hpos,h⟩,he⟩
    refine ⟨B,hB,hpos,?_⟩
    intro x hx y hy hyx f d hd hdf hf
    rw [h x hx y hy hyx f d hd hdf hf]
    exact congrFun (congrFun he ⟨f,by omega⟩) ⟨d,by omega⟩
  change IsClopen S
  rw [he]
  exact (isClopen_discrete _).preimage hc

theorem realises_closed {k : ℕ} (χ : ℕ → Fin k) (L : ℕ) :
    IsClosed {K : ℕ → ℕ → Fin k | Realises χ L K} :=
  (realises_clopen χ L).isClosed

theorem admissible_closed {k : ℕ} (χ : ℕ → Fin k) (L : ℕ) :
    IsClosed {P : ProbabilityMeasure (ℕ → ℕ → Fin k) |
      ∀ᵐ K ∂(P : Measure (ℕ → ℕ → Fin k)), Realises χ L K} := by
  let S := {K : ℕ → ℕ → Fin k | ¬ Realises χ L K}
  have hS : IsClopen S := (realises_clopen χ L).compl
  let g : C(ℕ → ℕ → Fin k, ℝ) := ⟨S.indicator 1,hS.continuous_indicator continuous_const⟩
  have hc : Continuous (fun P : ProbabilityMeasure (ℕ → ℕ → Fin k) =>
      (P : Measure (ℕ → ℕ → Fin k)).real S) := by
    refine (ProbabilityMeasure.continuous_integral_of_compactSpace g).congr ?_
    intro P
    exact integral_indicator_one hS.isOpen.measurableSet
  have hh := isClosed_eq hc (continuous_const (y := (0:ℝ)))
  simpa only [measureReal_def, ENNReal.toReal_eq_zero_iff, measure_ne_top, or_false, S, ae_iff] using hh

end
end BLMS.Colour

namespace BLMS.Colour
open MeasureTheory Filter Finset Topology
open scoped ENNReal Classical
noncomputable section

namespace Averaging

private def mixture {X : Type*} [MeasurableSpace X] {D : Finset ℕ} (hD : D.Nonempty)
    (μ : ℕ → ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨(D.card : ℝ≥0∞)⁻¹ • ∑ b ∈ D, (μ b : Measure X), by
    constructor
    have h : D.card ≠ 0 := hD.card_pos.ne'
    rw [smul_apply,sum_apply,smul_eq_mul]
    simp [ENNReal.inv_mul_cancel,h]⟩

private lemma mass {X : Type*} [MeasurableSpace X] {D : Finset ℕ} (hD : D.Nonempty) (μ : ℕ → ProbabilityMeasure X)
    (T : Set X) :
    (mixture hD μ : Measure X).real T = Average.mean D (fun b => (μ b : Measure X).real T) := by
  change ((D.card : ℝ≥0∞)⁻¹ • ∑ b ∈ D, (μ b : Measure X)).real T = _
  unfold Average.mean
  simp only [measureReal_def,smul_apply,sum_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  rw [ENNReal.toReal_sum (f := fun b => (μ b : Measure X) T) (fun _ _ => measure_ne_top _ _),div_eq_mul_inv,mul_comm]

private lemma full {X : Type*} [MeasurableSpace X] {D : Finset ℕ}
    (hD : D.Nonempty) (μ : ℕ → ProbabilityMeasure X) (p : X → Prop)
    (h : ∀ b ∈ D, ∀ᵐ x ∂(μ b : Measure X), p x) :
    ∀ᵐ x ∂(mixture hD μ : Measure X), p x := by
  rw [ae_iff,← measureReal_eq_zero_iff,mass]
  unfold Average.mean
  rw [sum_eq_zero,zero_div]
  exact fun b hb => (measureReal_eq_zero_iff).mpr (ae_iff.mp (h b hb))

variable {k : ℕ}
private abbrev Arr (k : ℕ) := ℕ → ℕ → Fin k
private abbrev Row (k : ℕ) := ℕ → Fin k

/-- A common average over positive scales works for all the rows.
The bound is uniform over measurable subsets of a row. -/
private theorem finite_law (χ : Row k) {L : ℕ} (hL : 0 < L) (h : Rows χ L)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (P : ProbabilityMeasure (Arr k)) (β : ProbabilityMeasure (Row k)),
      (∀ᵐ K ∂(P : Measure (Arr k)), Realises χ L K) ∧
      ∀ f : ℕ, 0 < f → f ≤ L → ∀ E : Set (Row k), MeasurableSet E →
        (β : Measure (Row k)).real E ≤
          (P : Measure (Arr k)).real ((fun K => K f) ⁻¹' E) + ε := by
  obtain ⟨γ,Q,hQ⟩ := h
  obtain ⟨D,U,hD,hp,hU,hu,hin⟩ := folner (Icc 1 L)
    (fun _ h => (mem_Icc.mp h).1) (1+ε) (by linarith)
  have hpos (b) (hb : b ∈ D) : 0 < b := hp _ (by
    simpa only [mul_one] using hin 1 (mem_Icc.mpr ⟨le_rfl,hL⟩) b hb)
  refine ⟨mixture hD Q,mixture hU γ,full hD Q _ (fun b hb => (hQ b (hpos b hb)).1),?_⟩
  intro f hf hfl E hE
  rw [mass,mass]
  refine (Average.compare hD hu hf (hin _ (mem_Icc.mpr ⟨hf,hfl⟩))
    (fun b => (γ b : Measure (Row k)).real E) (fun _ => measureReal_nonneg)
    (fun _ => measureReal_le_one)).trans_eq ?_
  unfold Average.mean
  congr 2
  refine sum_congr rfl fun b hb => ?_
  dsimp only
  rw [← (hQ b (hpos b hb)).2 f hf hfl, ProbabilityMeasure.toMeasure_map,
    measureReal_def,Measure.map_apply (measurable_pi_apply f) hE]
  rfl

private lemma clopen_eq {α β : ProbabilityMeasure (Row k)}
    (h : ∀ E : Set (Row k), IsClopen E →
      (α : Measure (Row k)).real E ≤ (β : Measure (Row k)).real E) : α = β := by
  have eq (E : Set (Row k)) (hE : IsClopen E) :
      (α : Measure (Row k)).real E = (β : Measure (Row k)).real E := by
    have hc := h Eᶜ hE.compl
    rw [measureReal_compl hE.isOpen.measurableSet,measureReal_compl hE.isOpen.measurableSet,
      probReal_univ,probReal_univ] at hc
    exact le_antisymm (h E hE) (by linarith)
  apply ProbabilityMeasure.toMeasure_injective
  let P (s : Finset ℕ) := (α : Measure (Row k)).map (s.restrict (π := fun _ => Fin k))
  refine IsProjectiveLimit.unique (α := fun _ : ℕ => Fin k) (P := P) (fun _ => rfl) ?_
  intro s
  apply Measure.ext_of_singleton
  intro x
  unfold P
  rw [Measure.map_apply s.measurable_restrict (measurableSet_singleton x),
    Measure.map_apply s.measurable_restrict (measurableSet_singleton x)]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (eq _ ((isClopen_discrete {x}).preimage s.continuous_restrict)).symm

private theorem mass_limit {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : ProbabilityMeasure X} {μs : ℕ → ProbabilityMeasure X}
    (ht : Tendsto μs atTop (𝓝 μ)) {S : Set X} (hS : IsClopen S) :
    Tendsto (fun i => (μs i : Measure X).real S) atTop (𝓝 ((μ : Measure X).real S)) := by
  have t := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto ht
    (E := S) (by rw [hS.frontier_eq]; simp)
  exact (NNReal.continuous_coe.tendsto _).comp t

end Averaging


open Averaging

/-- Passing to a weak limit gives a joint law with identical positive row marginals. -/
theorem common_law {k : ℕ} (χ : ℕ → Fin k) (h : ∀ L : ℕ, 0 < L → Rows χ L) :
    ∃ P : ProbabilityMeasure (ℕ → ℕ → Fin k),
      (∀ L, ∀ᵐ K ∂(P : Measure (ℕ → ℕ → Fin k)), Realises χ L K) ∧
      (∀ f : ℕ, 0 < f → P.map (fun K => K f) = P.map (fun K => K 1)) := by
  let ε (N : ℕ) : ℝ := 1 / (N+1 : ℝ)
  have aux (N : ℕ) := finite_law χ (Nat.succ_pos N) (h _ (Nat.succ_pos N))
    (ε N) (by unfold ε; positivity)
  choose P β hreal hrow using aux
  let : BorelSpace (Row k) := Pi.borelSpace (X := fun _ : ℕ => Fin k)
  let : BorelSpace (Arr k) := Pi.borelSpace (X := fun _ : ℕ => Row k)
  obtain ⟨⟨Q,γ⟩,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq (fun N => (P N,β N))
  have hP : Tendsto (fun i => P (φ i)) atTop (𝓝 Q) := (continuous_fst.tendsto _).comp ht
  have hβ : Tendsto (fun i => β (φ i)) atTop (𝓝 γ) := (continuous_snd.tendsto _).comp ht
  have he : Tendsto (fun i => ε (φ i)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have rows (f : ℕ) (hf : 0 < f) : γ = Q.map (fun K => K f) := by
    apply clopen_eq
    intro E hE
    rw [ProbabilityMeasure.toMeasure_map,measureReal_def,measureReal_def,
      Measure.map_apply (measurable_pi_apply f) hE.isOpen.measurableSet]
    have ht' := (mass_limit hP (hE.preimage (continuous_apply f))).add he
    rw [add_zero] at ht'
    refine le_of_tendsto_of_tendsto (mass_limit hβ hE) ht' ?_
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop f)] with i hi
    exact hrow (φ i) f hf (hi.trans (Nat.le_succ _)) E hE.isOpen.measurableSet
  refine ⟨Q, ?_,fun f hf => (rows f hf).symm.trans (rows 1 one_pos)⟩
  intro L
  refine (admissible_closed χ L).mem_of_tendsto hP ?_
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop L)] with i hi
  refine (hreal (φ i)).mono ?_
  rintro K ⟨B,hB,hpos,read⟩
  exact ⟨B,hB,hpos,fun x hx y hy hxy f d hd hdf hf =>
    read x hx y hy hxy f d hd hdf (hf.trans (hi.trans (Nat.le_succ _)))⟩

end
end BLMS.Colour


/-!
# Finite colourings and the simultaneous row laws

An integer n is assigned a block of k positions. The unique occupied
position in this block records its colour. In the binary symbolic model
the colour of dn is therefore a clopen observation. Grouping the entries
with the same ratio f/d gives one cylinder test for each distinct speed.
-/

namespace BLMS.Colour
open MeasureTheory Filter Topology Finset Endpoint Realisation
open scoped Classical
noncomputable section

variable {k : ℕ}

/-- An encoding with one occupied position in each block of k. -/
def encoding (χ : ℕ → Fin k) : Set ℕ :=
  {m | m % k = (χ (m/k)).val}

private lemma encoding_bit (χ : ℕ → Fin k) (m : ℕ) (i : Fin k) :
    k*m+i.val ∈ encoding χ ↔ i = χ m := by
  have hk : 0 < k := (Nat.zero_le _).trans_lt i.isLt
  change (k*m+i.val) % k = (χ ((k*m+i.val)/k)).val ↔ _
  rw [Nat.mul_add_div hk, Nat.div_eq_of_lt i.isLt, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  exact Fin.ext_iff.symm

private def select (χ : ℕ → Fin k) (w : Fin k → Bool) : Fin k :=
  if h : ∃ i, w i = true then h.choose else χ 0

private lemma select_eq (χ : ℕ → Fin k) (w : Fin k → Bool) (i : Fin k)
    (h : ∀ j, w j = true ↔ j = i) : select χ w = i := by
  have he : ∃ j, w j = true := ⟨i,(h i).mpr rfl⟩
  rw [select,dite_eq_left he]
  exact (h _).mp he.choose_spec

/-- Read the colour of dn from the k possible offsets. -/
def observation (χ : ℕ → Fin k) (d : ℕ) (z : Symbolic) : Fin k :=
  select χ fun i => z.1 (0,k*d,i.val)

lemma observation_continuous (χ : ℕ → Fin k) (d : ℕ) :
    Continuous (observation χ d) := by
  have h : Continuous (select χ) := continuous_of_discreteTopology
  exact h.comp (continuous_pi (fun i => (continuous_apply (0,k*d,i.val)).comp continuous_fst))

lemma observation_orbit (χ : ℕ → Fin k) (d n : ℕ) :
    observation χ d (symbolicOrbit (encoding χ) n) = χ (d*n) := by
  apply select_eq
  intro i
  have he : ((↑(k*d:ℕ):ℤ)*n+i.val).toNat = k*(d*n)+i.val := by
    rw [← Int.natCast_mul,← Int.natCast_add,Int.toNat_natCast,mul_assoc]
  simp only [symbolicOrbit,zero_add,he,decide_eq_true_eq]
  exact encoding_bit χ (d*n) i

/-- Outside the tested range we use a fixed colour. This makes the row
law an identity of distributions on the entire countable product. -/
def row (χ : ℕ → Fin k) (L b : ℕ) (y : Joining.Space) (d : ℕ) : Fin k :=
  if 0 < d ∧ d ≤ L then observation χ d (y (b*(L.factorial/d))) else χ 0

def array (χ : ℕ → Fin k) (L b : ℕ) (y : Joining.Space) (f : ℕ) : ℕ → Fin k :=
  if f ≤ L then row χ L (b*f) y else fun _ => χ 0

lemma row_meas (χ : ℕ → Fin k) (L b : ℕ) : Measurable (row χ L b) := by
  refine Measurable.of_eval fun d => ?_
  unfold row
  by_cases hd : 0 < d ∧ d ≤ L
  · simp only [ite_eq_left hd]
    exact (observation_continuous χ d).measurable.comp (measurable_pi_apply _)
  · simp only [ite_eq_right hd]
    exact measurable_const

lemma array_meas (χ : ℕ → Fin k) (L b : ℕ) : Measurable (array χ L b) := by
  refine Measurable.of_eval fun f => ?_
  unfold array
  by_cases hf : f ≤ L
  · simp only [ite_eq_left hf]
    exact row_meas _ _ _
  · simp only [ite_eq_right hf]
    exact measurable_const

lemma array_finite (χ : ℕ → Fin k) (L b : ℕ) : (Set.range (array χ L b)).Finite := by
  let R (K : ℕ → (ℕ → Fin k)) (f d : Fin (L+1)) := K f d
  refine Set.Finite.of_injOn (f:=R) (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
  funext f d
  by_cases hf : f ≤ L
  · by_cases hd : d ≤ L
    · exact congrFun (congrFun h ⟨f,by omega⟩) ⟨d,by omega⟩
    · simp [array,hf,row,hd]
  · simp [array,hf]

lemma array_ae (J : ProbabilityMeasure Joining.Space) (χ : ℕ → Fin k) (L b : ℕ) (p : (ℕ → (ℕ → Fin k)) → Prop)
    (h : ∀ᵐ y ∂(J : Measure Joining.Space), p (array χ L b y)) :
    ∀ᵐ K ∂(J.map (array χ L b) : Measure (ℕ → (ℕ → Fin k))), p K := by
  have hm : MeasurableSet {K | K ∈ Set.range (array χ L b) ∧ p K} :=
    by apply Set.Finite.measurableSet; exact (array_finite χ L b).subset (fun _ hk => hk.1)
  rw [ProbabilityMeasure.toMeasure_map]
  have hh := (ae_map_iff (μ := (J : Measure Joining.Space))
    (array_meas χ L b).aemeasurable hm).mpr (h.mono fun y hy => ⟨⟨y,rfl⟩,hy⟩)
  exact hh.mono fun _ hk => hk.2

private theorem positive_fibre (J : ProbabilityMeasure Joining.Space) (χ : ℕ → Fin k) (L b : ℕ) :
    ∀ᵐ y ∂(J : Measure Joining.Space), 0 < (J : Measure Joining.Space) {z | array χ L b z = array χ L b y} := by
  let : Fintype (Set.range (array χ L b)) := (array_finite χ L b).fintype
  have h : ∀ᵐ y ∂(J : Measure Joining.Space), ∀ k : Set.range (array χ L b),
      array χ L b y = k.val → 0 < (J : Measure Joining.Space) {z | array χ L b z = k.val} := by
    apply ae_all_iff.mpr
    intro k
    by_cases hp : 0 < (J : Measure Joining.Space) {z | array χ L b z = k.val}
    · exact .of_forall fun _ _ => hp
    · apply ae_iff.mpr
      refine measure_mono_null ?_ (nonpos_iff_eq_zero.mp (not_lt.mp hp))
      intro z hz
      exact of_not_not fun h => hz fun he => (h he).elim
  exact h.mono fun y hy => hy ⟨_,y,rfl⟩ rfl


open Joining

/-- Group the off-diagonal tests by their common speed. The speed is
b L! f/d, and each such speed contributes exactly one clopen set,
obtained by intersecting all observations of the corresponding ratio. -/
theorem group_ratios (χ : ℕ → Fin k) (L b : ℕ) (hb : 0 < b) (K : ℕ → ℕ → Fin k) :
    let a := b*L.factorial
    ∃ (S : Finset ℕ) (U : ℕ → Set Symbolic) (E : ℕ → ℕ → Set Symbolic)
      (c : ℕ → ℕ → ℕ),
      S.card ≤ L*L ∧ (∀ v ∈ S, a < v) ∧ (∀ v, IsClopen (U v)) ∧
      (∀ f d, 0 < d → d < f → f ≤ L → d*c f d = a*(f-d)) ∧
      (∀ f d, 0 < d → d ≤ f → f ≤ L → IsClopen (E f d)) ∧
      (∀ f d, 0 < d → d ≤ f → f ≤ L → ∀ n : ℕ, 0 < n →
        symbolicShift^[n] (symbolicOrbit (encoding χ) 0) ∈ E f d → χ (d*n) = K f d) ∧
      (∀ y : Space, array χ L b y = K → y a ∈ Realisation.diag L E ∧ y ∈ cylinder S U) ∧
      ∀ (n : ℕ) (y : Symbolic), y ∈ off L E symbolicShift c n ↔
        ∀ v ∈ S, symbolicShift^[(v-a)*n] y ∈ U v := by
  intro a
  let D := (Icc 1 L ×ˢ Icc 1 L).filter (fun z => z.2 < z.1)
  let speed (z : ℕ × ℕ) := b*z.1*(L.factorial/z.2)
  let S := D.image speed
  let E (f d : ℕ) : Set Symbolic := {x | observation χ d x = K f d}
  let c (f d : ℕ) := speed (f,d) - a
  let fiber (v : ℕ) := D.filter (fun z => speed z = v)
  let U (v : ℕ) := ⋂ z ∈ fiber v, E z.1 z.2
  have hmem (f d : ℕ) : (f,d) ∈ D ↔ 0 < d ∧ d < f ∧ f ≤ L := by
    simp only [D,mem_filter,mem_product,mem_Icc]
    omega
  have ha : 0 < a := Nat.mul_pos hb (Nat.factorial_pos L)
  have hs (f d : ℕ) (hd : 0 < d) (hdL : d ≤ L) : d * speed (f,d) = a*f := by
    have hdiv := Nat.dvd_factorial hd hdL
    change d * (b*f*(L.factorial/d)) = b * L.factorial * f
    rw [mul_left_comm d, Nat.mul_div_cancel' hdiv]
    ring
  have hE (f d : ℕ) : IsClopen (E f d) :=
    (isClopen_discrete {K f d}).preimage (observation_continuous χ d)
  have hU (v : ℕ) : IsClopen (U v) :=
    ⟨isClosed_biInter fun _ _ => (hE _ _).isClosed,
      isOpen_biInter_finset fun _ _ => (hE _ _).isOpen⟩
  have hsize : S.card ≤ L*L := by
    refine card_image_le.trans ((card_filter_le _ _).trans ?_)
    simp [Nat.card_Icc]
  refine ⟨S,U,E,c,hsize,?_,hU,?_,fun _ _ _ _ _ => hE _ _,?_,?_,?_⟩
  · intro v hv
    obtain ⟨⟨f,d⟩,hz,rfl⟩ := mem_image.mp hv
    obtain ⟨hd,hdf,hf⟩ := (hmem f d).mp hz
    apply (Nat.mul_lt_mul_left hd).mp
    rw [hs f d hd (hdf.le.trans hf),mul_comm d]
    exact Nat.mul_lt_mul_of_pos_left hdf ha
  · intro f d hd hdf hf
    unfold c
    rw [Nat.mul_sub,hs f d hd (hdf.le.trans hf), Nat.mul_sub a, mul_comm d]
  · intro f d _ _ _ n _ hy
    rw [orbit_iterate,zero_add] at hy
    change observation χ d (symbolicOrbit (encoding χ) n) = K f d at hy
    rwa [observation_orbit] at hy
  · intro y hy
    have read (f d : ℕ) (hd : 0 < d) (hdf : d ≤ f) (hf : f ≤ L) :
        y (speed (f,d)) ∈ E f d := by
      have hh := congrFun (congrFun hy f) d
      change observation χ d (y (b*f*(L.factorial/d))) = K f d
      simpa only [array,ite_eq_left hf,row,ite_eq_left (And.intro hd (hdf.trans hf))] using hh
    constructor
    · refine Set.mem_iInter₂.mpr fun f hf => ?_
      obtain ⟨hp,hl⟩ := mem_Icc.mp hf
      have h0 : speed (f,f) = a := Nat.mul_left_cancel hp
        ((hs f f hp hl).trans (mul_comm _ _))
      rw [← h0]
      exact read f f hp le_rfl hl
    · intro v _
      refine Set.mem_iInter₂.mpr ?_
      rintro ⟨f,d⟩ hz
      obtain ⟨hd,hdf,hf⟩ := (hmem f d).mp (mem_filter.mp hz).1
      rw [← (mem_filter.mp hz).2]
      exact read f d hd hdf.le hf
  · intro n y
    constructor
    · intro hy v _
      refine Set.mem_iInter₂.mpr ?_
      rintro ⟨f,d⟩ hz
      obtain ⟨hd,hdf,hf⟩ := (hmem f d).mp (mem_filter.mp hz).1
      rw [← (mem_filter.mp hz).2]
      exact Set.mem_iInter₂.mp (Set.mem_iInter₂.mp hy f
        (mem_Icc.mpr ⟨hd.trans hdf,hf⟩)) d (mem_Ico.mpr ⟨hd,hdf⟩)
    · intro hy
      refine Set.mem_iInter₂.mpr fun f hf => Set.mem_iInter₂.mpr fun d hd => ?_
      obtain ⟨hp,hdf⟩ := mem_Ico.mp hd
      have hz := (hmem f d).mpr ⟨hp,hdf,(mem_Icc.mp hf).2⟩
      exact Set.mem_iInter₂.mp (hy _ (mem_image_of_mem speed hz)) (f,d)
        (mem_filter.mpr ⟨hz,rfl⟩)

/-- The tests are imposed on finite sets of powers strictly above a.
No test is required at zero speed. -/
theorem realises_of_tests (χ : ℕ → Fin k) (J : ProbabilityMeasure Space) (L b : ℕ)
    (hb : 0 < b)
    (h : ∀ (S : Finset ℕ) (U : ℕ → Set Symbolic),
      S.card ≤ L*L → (∀ v ∈ S, b*L.factorial < v) → (∀ v, IsClopen (U v)) →
        Tests (encoding χ) J (b*L.factorial) S U) :
    ∀ᵐ y ∂(J : Measure Space), Realises χ L (array χ L b y) := by
  filter_upwards [positive_fibre J χ L b] with y hy
  let a := b * L.factorial
  obtain ⟨S,U,E,c,hsize,hS,hU,hc,hE,hr,hm,ho⟩ := group_ratios χ L b hb (array χ L b y)
  obtain ⟨l,r,hlen,ht⟩ := h S U hsize hS hU
  have hd : IsClopen (Realisation.diag L E) := by
    have h' (f) (hf : f ∈ Icc 1 L) := hE f f (mem_Icc.mp hf).1 le_rfl (mem_Icc.mp hf).2
    exact ⟨isClosed_biInter (fun i hi => (h' i hi).isClosed),
      isOpen_biInter_finset (fun i hi => (h' i hi).isOpen)⟩
  have hp : 0 < anchor J a S U (Realisation.diag L E) := by
    have hd' := hd.isClosed.measurableSet
    rw [anchor, Measure.map_apply (measurable_pi_apply a) hd',
      Measure.restrict_apply (hd'.preimage (measurable_pi_apply a))]
    exact hy.trans_le (measure_mono fun z hz => hm z hz)
  have he : off L E symbolicShift c = shifted a S U :=
    funext fun n => Set.ext (ho n)
  let I := fun N => Ioc (l N) (r N)
  have hI : Tendsto (fun i => (I i).card) atTop atTop := by
    simpa only [I,Nat.card_Ioc] using hlen
  let z (n : ℕ) := symbolicShift^[a*n] (symbolicOrbit (encoding χ) 0)
  have hV (n : ℕ) : IsClopen (shifted a S U n) := by
    have hset : shifted a S U n = ⋂ v ∈ S, symbolicShift^[(v-a)*n] ⁻¹' U v := by
      ext
      simp [shifted]
    rw [hset]
    exact ⟨isClosed_biInter fun v _ => (hU v).isClosed.preimage (symbolicShift.continuous.iterate _),
      isOpen_biInter_finset fun v _ => (hU v).isOpen.preimage (symbolicShift.continuous.iterate _)⟩
  obtain ⟨s,hmono,hpos,h₁,h₂⟩ := Realisation.extract (anchor J a S U) z (shifted a S U)
    (Realisation.diag L E) hd hp hV I hI (fun F hF hf =>
      ⟨observed (encoding χ) J a S U F l r,by simp [observed,I,z],ht F hF hf⟩)
  have ha : 0 < a := Nat.mul_pos hb (Nat.factorial_pos L)
  have hstrict : StrictMono (fun i => a * s i) := fun _ _ hij =>
    Nat.mul_lt_mul_of_pos_left (hmono hij) ha
  refine ⟨Set.range (fun i => a*s i), Set.infinite_range_of_injective hstrict.injective, ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact Nat.mul_pos ha (hpos i)
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hji f d hd hdf hf
  have hpi := Nat.mul_pos ha (hpos i)
  have hf' : f ∈ Icc 1 L := mem_Icc.mpr ⟨hd.trans_le hdf,hf⟩
  rcases hdf.eq_or_lt with rfl | hlt
  · simp only [Nat.sub_self,zero_mul,add_zero]
    exact hr d d hd le_rfl hf _ hpi (Set.mem_iInter₂.mp (h₁ i) d hf')
  have hhit : symbolicShift^[c f d * s j + a * s i] (symbolicOrbit (encoding χ) 0) ∈ E f d := by
    rw [Function.iterate_add_apply]
    have hv := h₂ i j (hstrict.lt_iff_lt.mp hji)
    rw [← he] at hv
    exact Set.mem_iInter₂.mp (Set.mem_iInter₂.mp hv f hf') d (mem_Ico.mpr ⟨hd,hlt⟩)
  have hχ := hr f d hd hlt.le hf _ (Nat.add_pos_right _ hpi) hhit
  rw [Nat.mul_add,← Nat.mul_assoc d (c f d),hc f d hd hlt hf] at hχ
  rw [show d * (a*s i) + (f-d)*(a*s j) = a*(f-d)*s j + d*(a*s i) by ring]
  exact hχ

theorem rows_of_tests (χ : ℕ → Fin k) (J : ProbabilityMeasure Space) (L : ℕ)
    (h : ∀ b : ℕ, 0 < b → ∀ (S : Finset ℕ) (U : ℕ → Set Symbolic),
      S.card ≤ L*L → (∀ v ∈ S, b*L.factorial < v) → (∀ v, IsClopen (U v)) →
        Tests (encoding χ) J (b*L.factorial) S U) : Rows χ L := by
  refine ⟨fun b => J.map (row χ L b), fun b => J.map (array χ L b), fun b hb =>
    ⟨array_ae J χ L b _ (realises_of_tests χ J L b hb (h b hb)), ?_⟩⟩
  intro f _ hf
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map, Measure.map_map (measurable_pi_apply f) (array_meas _ _ _)]
  exact congrArg (fun g => (J : Measure Space).map g) (by ext y d; simp [array,hf])

/-- The same family of product models used for the density assertion,
with every finite collection of clopen observations available. -/
def Models : Prop :=
  ∀ (A : Set ℕ) (μ : ProbabilityMeasure Symbolic),
    Ergodic symbolicShift (μ : Measure Symbolic) →
    (∀ᵐ z ∂(μ : Measure Symbolic), ∀ k : ℕ,
      z ∈ closure (Set.range fun n => symbolicOrbit A (n+k))) →
    ∀ L : ℕ, 0 < L → ∃ J : ProbabilityMeasure Joining.Space, Joining.Marginals J μ ∧
      MeasurePreserving Joining.shift (J : Measure Joining.Space) J ∧
      ∀ b : ℕ, 0 < b → Joining.HasModels A J (b*L.factorial) (L*L)

/-- For the finite-colour assertion one ergodic component suffices. -/
theorem rows_of_models (h : Models) {k : ℕ} (χ : ℕ → Fin k) (L : ℕ) (hL : 0 < L) :
    Rows χ L := by
  obtain ⟨J,_,w,ν,_,hw,hν,_⟩ := Components.symbolic_approximation
    (hasDensity_banachLogDensity (encoding χ)) (fun _ : Unit => 1)
    (fun _ => 1) (fun _ => 1) (fun _ => one_pos) (fun _ => one_pos)
    (fun _ => one_pos) (fun _ => by simp) one_pos
  have hj : Nonempty J := by
    by_contra! e
    simp at hw
  obtain ⟨j⟩ := hj
  obtain ⟨Ξ,_,_,hh⟩ := h (encoding χ) (ν j) (hν j).1 (hν j).2 L hL
  apply rows_of_tests χ Ξ L
  intro b hb S U hsize hS hU
  obtain ⟨l,r,hlen,hp⟩ := hh b hb S U hsize hS hU
  exact tests_of_product hlen hp

end
end BLMS.Colour


namespace BLMS.Colour
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section

variable {k : ℕ}

def scale (u : ℕ) (s : ℕ → Fin k) : ℕ → Fin k := fun n => s (u*n)

def rescale (u : ℕ) (K : ℕ → ℕ → Fin k) : ℕ → ℕ → Fin k :=
  fun f => scale u (K (u*f))

theorem rescale_cts (u : ℕ) : Continuous (rescale (k := k) u) := by
  unfold rescale scale
  fun_prop

namespace Invariance

private abbrev Panel (k : ℕ) := ℕ → ℕ → Fin k
private abbrev Law (k : ℕ) := ProbabilityMeasure (Panel k)
private def ev (f : Panel k → ℝ) (μ : Law k) := ∫ x, f x ∂(μ : Measure (Panel k))

private theorem ev_cts {f : Panel k → ℝ} (hf : Continuous f) : Continuous (ev f) :=
  ProbabilityMeasure.continuous_integral
    (BoundedContinuousFunction.mkOfCompact (⟨f,hf⟩ : C(Panel k,ℝ)))

private theorem commute (f : Panel k → ℝ) (u v : ℕ) :
    (f ∘ rescale u) ∘ rescale v = (f ∘ rescale v) ∘ rescale u := by
  ext s
  change f (rescale u (rescale v s)) = f (rescale v (rescale u s))
  congr 1
  ext n d
  simp [rescale,scale, Nat.mul_left_comm]

private def Half (P : Set (Law k)) : Prop :=
  ∀ μ ∈ P, ∀ ν ∈ P, ∃ σ ∈ P, ∀ f : Panel k → ℝ, Continuous f →
    ev f σ = (ev f μ + ev f ν)/2

private def Stable (P : Set (Law k)) : Prop :=
  ∀ μ ∈ P, ∀ u : ℕ, 0 < u → ∃ ν ∈ P, ∀ f : Panel k → ℝ, Continuous f →
    ev f ν = ev (f ∘ rescale u) μ

private def Fixed (μ : Law k) (u : ℕ) : Prop :=
  ∀ f : Panel k → ℝ, Continuous f → ev (f ∘ rescale u) μ = ev f μ

/-- The law obtained by averaging the first 2^m iterates differs from its
image only through the two end terms. -/
private theorem fixed {P : Set (Law k)} (hp : IsClosed P) (hne : P.Nonempty)
    (hm : Half P) (hd : Stable P) (u : ℕ) (hu : 0 < u) :
    ∃ μ ∈ P, Fixed μ u := by
  obtain ⟨x,hx⟩ := hne
  have avg (m : ℕ) : ∃ y ∈ P, ∃ r : ℕ, 0 < r ∧
      ∀ f : Panel k → ℝ, Continuous f →
        ev (f ∘ rescale u) y - ev f y =
          (1/2 : ℝ)^m * (ev (f ∘ rescale r) x - ev f x) := by
    induction m with
    | zero => exact ⟨x,hx,u,hu,by simp⟩
    | succ m ih =>
      obtain ⟨y,hy,r,hr,hf⟩ := ih
      obtain ⟨z,hz,hz'⟩ := hd y hy r hr
      obtain ⟨w,hw,hw'⟩ := hm y hy z hz
      refine ⟨w,hw,r*r,Nat.mul_pos hr hr,fun f h => ?_⟩
      have h' := hf (f ∘ rescale r) (h.comp (rescale_cts r))
      have hsq : (f ∘ rescale r) ∘ rescale r = f ∘ rescale (r*r) := by
        ext s
        simp only [Function.comp_apply]
        congr 1
        ext n d
        simp [rescale,scale,mul_assoc]
      rw [hsq,commute f r u] at h'
      rw [hw' _ (h.comp (rescale_cts u)), hw' _ h, hz' _ (h.comp (rescale_cts u)),
        hz' _ h, pow_succ]
      linarith [hf f h]
  choose y hy r hr hfr using avg
  obtain ⟨μ,hμ,φ,hφ,ht⟩ := hp.isCompact.tendsto_subseq hy
  refine ⟨μ,hμ,fun f hf => ?_⟩
  obtain ⟨z,_,hz⟩ := hp.isCompact.exists_isMaxOn ⟨x,hx⟩
    (((ev_cts hf).sub (continuous_const (y := ev f x))).abs.continuousOn)
  have hl := (((ev_cts (hf.comp (rescale_cts u))).tendsto μ).comp ht).sub
    (((ev_cts hf).tendsto μ).comp ht)
  have hr' := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const |ev f z - ev f x|).comp hφ.tendsto_atTop
  rw [zero_mul] at hr'
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply le_of_tendsto_of_tendsto hl.abs hr'
  filter_upwards with m
  change |ev (f ∘ rescale u) (y (φ m)) - ev f (y (φ m))| ≤
    (1/2:ℝ)^(φ m) * |ev f z - ev f x|
  obtain ⟨w,hw,hw'⟩ := hd x hx (r (φ m)) (hr _)
  rw [hfr _ _ hf,← hw' _ hf,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1/2:ℝ)^(φ m))]
  exact mul_le_mul_of_nonneg_left (hz hw) (by positivity)


private theorem simultaneous {P : Set (Law k)} (hp : IsClosed P)
    (hm : Half P) (hd : Stable P) (hne : P.Nonempty) :
    ∃ μ ∈ P, ∀ u : ℕ, 0 < u → Fixed μ u := by
  let K (m : ℕ) : Set (Law k) := {μ | μ ∈ P ∧ (∀ u : ℕ, 0 < u → u ≤ m → Fixed μ u)}
  have hc (m : ℕ) : IsClosed (K m) := by
    unfold K Fixed
    simp only [Set.ofPred_and,Set.ofPred_forall,Set.ofPred_mem_eq]
    refine hp.inter ?_
    refine isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun f => isClosed_iInter fun hf => ?_
    exact isClosed_eq (ev_cts (hf.comp (rescale_cts u))) (ev_cts hf)
  have hh (m : ℕ) : Half (K m) := by
    rintro x ⟨hx,hxf⟩ y ⟨hy,hyf⟩
    obtain ⟨z,hz,hz'⟩ := hm x hx y hy
    refine ⟨z,⟨hz,?_⟩,hz'⟩
    intro u hu hu' f hf
    rw [hz' _ (hf.comp (rescale_cts u)),hz' _ hf,
      hxf u hu hu' f hf,hyf u hu hu' f hf]
  have hs (m : ℕ) : Stable (K m) := by
    rintro x ⟨hx,hxf⟩ v hv
    obtain ⟨y,hy,hy'⟩ := hd x hx v hv
    refine ⟨y,⟨hy,?_⟩,hy'⟩
    intro u hu hu' f hf
    rw [hy' _ (hf.comp (rescale_cts u)),hy' _ hf,commute]
    exact hxf u hu hu' _ (hf.comp (rescale_cts v))
  have hnonempty (m : ℕ) : (K m).Nonempty := by
    induction m with
    | zero =>
      obtain ⟨x,hx⟩ := hne
      exact ⟨x,hx,fun _ hu hu' => by omega⟩
    | succ m ih =>
      obtain ⟨x,⟨hx,hxf⟩,he⟩ := fixed (hc m) ih (hh m) (hs m) (m+1) (by omega)
      refine ⟨x,hx,fun u hu hu' => ?_⟩
      rcases eq_or_lt_of_le hu' with rfl | hlt
      · exact he
      exact hxf u hu (by omega)
  have hmono (m : ℕ) : K (m+1) ⊆ K m := by
    rintro x ⟨hx,hxf⟩
    exact ⟨hx,fun u hu hu' => hxf u hu (by omega)⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K hmono hnonempty (hc 0).isCompact hc
  exact ⟨x,(Set.mem_iInter.mp hx 0).1,fun u hu => (Set.mem_iInter.mp hx u).2 u hu le_rfl⟩

private theorem scaled_realises {χ : ℕ → Fin k} {L u : ℕ} (hu : 0 < u)
    {K : Panel k} (h : Realises χ (u*L) K) : Realises χ L (rescale u K) := by
  obtain ⟨B,hB,hp,hr⟩ := h
  have hinj : Function.Injective (fun x : ℕ => u*x) := fun _ _ he => Nat.mul_left_cancel hu he
  refine ⟨(fun x => u*x) '' B,hB.image hinj.injOn,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact Nat.mul_pos hu (hp x hx)
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy f d hd hdf hf
    have h₁ : y < x := (Nat.mul_lt_mul_left hu).mp hxy
    have e := hr x hx y hy h₁ (u*f) (u*d) (Nat.mul_pos hu hd) (Nat.mul_le_mul_left u hdf)
      (Nat.mul_le_mul_left u hf)
    rw [← Nat.mul_sub, mul_assoc, mul_assoc,
      mul_left_comm u d x, mul_left_comm u (f-d) y] at e
    exact e

private def Family (χ : ℕ → Fin k) : Set (Law k) :=
  {μ | (∀ L, ∀ᵐ K ∂(μ : Measure (Panel k)), Realises χ L K) ∧
    ∀ f g : ℕ, 0 < f → 0 < g → ∀ w : (ℕ → Fin k) → ℝ, Continuous w →
      ev (fun K => w (K f)) μ = ev (fun K => w (K g)) μ}

private theorem closed_family (χ : ℕ → Fin k) : IsClosed (Family χ) := by
  unfold Family
  rw [Set.ofPred_and,Set.ofPred_forall]
  refine (isClosed_iInter (admissible_closed χ)).inter ?_
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun f => isClosed_iInter fun g => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun w => isClosed_iInter fun hw => ?_
  exact isClosed_eq (ev_cts (hw.comp (continuous_apply f))) (ev_cts (hw.comp (continuous_apply g)))

private theorem half_family (χ : ℕ → Fin k) : Half (Family χ) := by
  rintro μ ⟨hμ,hμ'⟩ ν ⟨hν,hν'⟩
  let σ : Law k := ⟨(2 : ENNReal)⁻¹ •
    ((μ : Measure (Panel k)) + (ν : Measure (Panel k))), ⟨by
      rw [smul_apply, smul_eq_mul, add_apply, measure_univ, measure_univ,
        mul_add, mul_one, ENNReal.inv_two_add_inv_two]⟩⟩
  have avg (f : Panel k → ℝ) (hf : Continuous f) :
      ev f σ = (ev f μ + ev f ν)/2 := by
    have hi := HasCompactSupport.of_compactSpace f
    unfold ev σ
    rw [ProbabilityMeasure.coe_mk, integral_smul_measure, integral_add_measure
      (hf.integrable_of_hasCompactSupport hi) (hf.integrable_of_hasCompactSupport hi),
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    ring
  refine ⟨σ,⟨?_,?_⟩,avg⟩
  · intro L
    rw [ae_iff]
    unfold σ
    rw [ProbabilityMeasure.coe_mk, smul_apply, add_apply, ae_iff.mp (hμ L),
      ae_iff.mp (hν L),add_zero,smul_zero]
  · intro f g hf hg w hw
    rw [avg (fun K => w (K f)) (hw.comp (continuous_apply f)),avg (fun K => w (K g)) (hw.comp (continuous_apply g)),
      hμ' f g hf hg w hw,hν' f g hf hg w hw]

private theorem stable_family (χ : ℕ → Fin k) : Stable (Family χ) := by
  rintro μ ⟨hμ,hμ'⟩ u hu
  let ν := μ.map (rescale u)
  have hc : Measurable (rescale (k := k) u) := (rescale_cts u).measurable
  have he (f : Panel k → ℝ) (hf : Continuous f) : ev f ν = ev (f ∘ rescale u) μ := by
    unfold ev ν
    rw [ProbabilityMeasure.toMeasure_map, integral_map hc.aemeasurable hf.aestronglyMeasurable]
    rfl
  refine ⟨ν,⟨?_,?_⟩,he⟩
  · intro L
    unfold ν
    rw [ProbabilityMeasure.toMeasure_map,ae_map_iff hc.aemeasurable
      (realises_closed χ L).measurableSet]
    exact (hμ (u*L)).mono (fun _ h => scaled_realises hu h)
  · intro f g hf hg w hw
    rw [he (fun K => w (K f)) (hw.comp (continuous_apply f)),he (fun K => w (K g)) (hw.comp (continuous_apply g))]
    exact hμ' _ _ (Nat.mul_pos hu hf) (Nat.mul_pos hu hg) (w ∘ scale u)
      (hw.comp (by unfold scale; fun_prop))

private theorem project_ev (μ : Law k) (f : ℕ) (w : (ℕ → Fin k) → ℝ) (hw : Continuous w) :
    ev (fun K => w (K f)) μ = ∫ s, w s ∂(μ.map (fun K => K f) : Measure (ℕ → Fin k)) := by
  rw [ProbabilityMeasure.toMeasure_map,integral_map (measurable_pi_apply f).aemeasurable
    hw.aestronglyMeasurable]
  rfl

/-- Joint realisability and a common row law are preserved by averaging
over dilations. The common row law can therefore be taken invariant. -/
theorem invariant_rows (χ : ℕ → Fin k) (P : ProbabilityMeasure (ℕ → ℕ → Fin k))
    (hr : ∀ L, ∀ᵐ K ∂(P : Measure (ℕ → ℕ → Fin k)), Realises χ L K)
    (he : ∀ f : ℕ, 0 < f → P.map (fun K => K f) = P.map (fun K => K 1)) :
    ∃ (μ : ProbabilityMeasure (ℕ → Fin k)) (Q : ProbabilityMeasure (ℕ → ℕ → Fin k)),
      (∀ u : ℕ, 0 < u → MeasurePreserving (scale u) (μ : Measure (ℕ → Fin k)) μ) ∧
      (∀ L, ∀ᵐ K ∂(Q : Measure (ℕ → ℕ → Fin k)), Realises χ L K) ∧
      ∀ f : ℕ, 0 < f → ∀ w : (ℕ → Fin k) → ℝ, Continuous w →
        (∫ K, w (K f) ∂(Q : Measure (ℕ → ℕ → Fin k))) = ∫ s, w s ∂(μ : Measure (ℕ → Fin k)) := by
  have hne : (Family χ).Nonempty := by
    refine ⟨P,hr,?_⟩
    intro f g hf hg w hw
    rw [project_ev P f w hw,project_ev P g w hw,he f hf,he g hg]
  obtain ⟨Q,⟨hQ,hrow⟩,hfix⟩ := simultaneous (closed_family χ) (half_family χ)
    (stable_family χ) hne
  let μ := Q.map (fun K => K 1)
  have h (f : ℕ) (hf : 0 < f) (w : (ℕ → Fin k) → ℝ) (hw : Continuous w) :
      ev (fun K => w (K f)) Q = ∫ s, w s ∂(μ : Measure (ℕ → Fin k)) :=
    (hrow f 1 hf one_pos w hw).trans (project_ev Q 1 w hw)
  refine ⟨μ,Q,?_,hQ,h⟩
  intro u hu
  have hc : Continuous (scale (k := k) u) := by unfold scale; fun_prop
  refine ⟨hc.measurable,ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  rw [integral_map hc.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  have ht := hfix u hu (fun K => f (K 1)) (f.continuous.comp (continuous_apply 1))
  simp only [Function.comp_def,rescale,mul_one] at ht
  exact ((h u hu (f ∘ scale u) (f.continuous.comp hc)).symm.trans ht).trans
    (h 1 one_pos f f.continuous)

end Invariance
end
end BLMS.Colour

namespace BLMS.Colour
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section

/-- Restriction of a colouring to the positive indices up to f. -/
def initial {k : ℕ} (f : ℕ) (s : ℕ → Fin k) : ↥(Icc 1 f) → Fin k := fun i => s i

/-- Maximising on the compact set of realisable arrays gives the exact
expectation. No positivity or normalisation of the weights is needed. -/
theorem proposition_of_common_law {k : ℕ} (χ : ℕ → Fin k)
    (P : ProbabilityMeasure (ℕ → ℕ → Fin k))
    (hr : ∀ L, ∀ᵐ K ∂(P : Measure (ℕ → ℕ → Fin k)), Realises χ L K)
    (he : ∀ f : ℕ, 0 < f → P.map (fun K => K f) = P.map (fun K => K 1)) :
    ∃ μ : ProbabilityMeasure (ℕ → Fin k),
      (∀ u : ℕ, 0 < u → MeasurePreserving (scale u) (μ : Measure (ℕ → Fin k)) μ) ∧
      ∀ L : ℕ, ∀ w : (f : ℕ) → (↥(Icc 1 f) → Fin k) → ℝ, ∃ K, Realises χ L K ∧
        (∑ f ∈ Icc 1 L, ∫ s, w f (initial f s) ∂(μ : Measure (ℕ → Fin k))) ≤
          ∑ f ∈ Icc 1 L, w f (initial f (K f)) := by
  obtain ⟨μ,Q,hinv,hQ,hrow⟩ := Invariance.invariant_rows χ P hr he
  refine ⟨μ,hinv,?_⟩
  intro L w
  let W (f : ℕ) (s : ℕ → Fin k) := w f (initial f s)
  have hW (f : ℕ) : Continuous (W f) :=
    (continuous_of_discreteTopology (f := w f)).comp (by unfold initial; fun_prop)
  let score (K : ℕ → ℕ → Fin k) := ∑ f ∈ Icc 1 L, W f (K f)
  have hs : Continuous score := continuous_finsetSum _ fun f _ =>
    (hW f).comp (continuous_apply f)
  obtain ⟨K,hK,hmax⟩ := (realises_closed χ L).isCompact.exists_isMaxOn
    (hQ L).exists hs.continuousOn
  refine ⟨K,hK,?_⟩
  have hbound : (∫ H, score H ∂(Q : Measure (ℕ → ℕ → Fin k))) ≤ score K := by
    calc
      _ ≤ (∫ _ : ℕ → ℕ → Fin k, score K ∂(Q : Measure (ℕ → ℕ → Fin k))) :=
        integral_mono_ae (hs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const _) ((hQ L).mono fun _ h => hmax h)
      _ = _ := by simp
  refine le_trans (le_of_eq ?_) hbound
  unfold score
  rw [integral_finsetSum]
  · refine sum_congr rfl fun f hf => ?_
    exact (hrow f (mem_Icc.mp hf).1 (W f) (hW f)).symm
  · intro f _
    exact ((hW f).comp (continuous_apply f)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end
end BLMS.Colour

namespace BLMS
open MeasureTheory Finset

/-- The finite-colouring assertion of Proposition 2.1, assuming the
joint models. The same dilation-invariant law works for every row bound
and every family of real-valued weights. -/
theorem proposition_2_1_colour (h : Colour.Models) {k : ℕ} (χ : ℕ → Fin k) :
    ∃ μ : ProbabilityMeasure (ℕ → Fin k),
      (∀ u : ℕ, 0 < u → MeasurePreserving (Colour.scale u) (μ : Measure (ℕ → Fin k)) μ) ∧
      ∀ L : ℕ, ∀ w : (f : ℕ) → (↥(Icc 1 f) → Fin k) → ℝ, ∃ K, Colour.Realises χ L K ∧
        (∑ f ∈ Icc 1 L, ∫ s, w f (Colour.initial f s) ∂(μ : Measure (ℕ → Fin k))) ≤
          ∑ f ∈ Icc 1 L, w f (Colour.initial f (K f)) := by
  obtain ⟨P,hr,he⟩ := Colour.common_law χ (Colour.rows_of_models h χ)
  exact Colour.proposition_of_common_law χ P hr he

end BLMS


namespace BLMS.Joining
open Filter Finset MeasureTheory Topology Endpoint FactorOrbit
open scoped Classical ENNReal
noncomputable section

/-- A factor for one probability law suffices simultaneously for all
speeds and every family of at most k translated tests. -/
theorem models_of_factor (A : Set ℕ) (μ : ProbabilityMeasure Symbolic)
    (he : Ergodic symbolicShift (μ : Measure Symbolic))
    (hs : ∀ᵐ x ∂(μ : Measure Symbolic), ∀ j : ℕ,
      x ∈ closure (Set.range fun n => symbolicOrbit A (n+j)))
    (k : ℕ) (h : FactorInput (μ : Measure Symbolic) (k+2)) :
    ∃ J : ProbabilityMeasure Space, Marginals J μ ∧
      MeasurePreserving shift (J : Measure Space) J ∧
      ∀ a : ℕ, 0 < a → HasModels A J a k := by
  obtain ⟨Z,tZ,mZ,bZ,cZ,sZ,dZ,sbZ,S,p,hp,hcomm,hchar,hd,hu⟩ := h
  have hclock := clock_factor he hs hp hchar
  have hs' : ∀ᵐ y ∂(μ : Measure Symbolic), y ∈ closure (Set.range (symbolicOrbit A)) := by
    filter_upwards [hs] with y hy
    simpa only [add_zero] using hy 0
  obtain ⟨z,l₀,r₀,hlen₀,hboth⟩ :=
    graph_generic A (μ : Measure Symbolic) he hs' S p hp hcomm hd
  obtain ⟨l,r,hlen,hjoint,hfact⟩ := clock_generic hp S z l₀ r₀ hlen₀ hboth
  obtain ⟨ξ,hi,hgen,hξ⟩ := factor_orbit S z (hu z)
    (fun v => ((v:ℝ≥0∞) • (μ : Measure Symbolic).restrict (clock v)).map p)
    l r hlen hfact
  let ν := (μ : Measure Symbolic).map p
  have hmap : MeasurePreserving p (μ : Measure Symbolic) ν := ⟨hp,rfl⟩
  have : IsProbabilityMeasure ν := probability_image hp
  have hS : MeasurePreserving S ν ν :=
    invariant_image he.toMeasurePreserving S.measurable hp hcomm
  let J : ProbabilityMeasure Space :=
    ⟨kernelJoin (fiberKernel (μ : Measure Symbolic) p) (ξ : Measure (ℕ → Z)),inferInstance⟩
  have hm : Marginals J μ := kernel_marginal p hmap hclock hξ
  refine ⟨J,hm,?_,?_⟩
  · exact kernelJoin_invariant_of_ac _ _ symbolicShift.measurable hi
      (kernel_marginal_ac p hmap hξ)
      (fiber_iterate_ae (T := symbolicShift.toMeasurableEquiv) (S := S.toMeasurableEquiv)
        hmap he.toMeasurePreserving hS hcomm)
  · intro a ha
    exact models_at_speed he hs hp hcomm hchar z (hu z) _ hi hgen hξ rfl hm
      a ha (l a) (r a) (hlen a ha) (hjoint a ha)

end
end BLMS.Joining

namespace BLMS
open Filter Finset MeasureTheory Topology Endpoint
open scoped Classical
noncomputable section

/-- The structural assertion about ergodic systems used in Section 3.
It does not involve the set A, its density, or any sums or colourings. -/
def FactorTheorem : Prop :=
  ∀ μ : ProbabilityMeasure Symbolic, Ergodic symbolicShift (μ : Measure Symbolic) →
    ∀ k : ℕ, Joining.FactorInput (μ : Measure Symbolic) (k+2)

theorem models_of_structure (h : FactorTheorem) : Colour.Models := by
  intro A μ he hs L _
  obtain ⟨J,hm,hi,hJ⟩ :=
    Joining.models_of_factor A μ he hs (L*L) (h μ he (L*L))
  exact ⟨J,hm,hi,fun b hb => hJ (b*L.factorial) (Nat.mul_pos hb (Nat.factorial_pos _))⟩

theorem joining_of_structure (h : FactorTheorem) : JoiningHyp :=
  Joining.joining_of_models (models_of_structure h)

theorem prop_2_1_colour_of_structure (h : FactorTheorem) {k : ℕ} (χ : ℕ → Fin k) :
    ∃ μ : ProbabilityMeasure (ℕ → Fin k),
      (∀ u : ℕ, 0 < u → MeasurePreserving (Colour.scale u) (μ : Measure (ℕ → Fin k)) μ) ∧
      ∀ L : ℕ, ∀ w : (f : ℕ) → (↥(Icc 1 f) → Fin k) → ℝ, ∃ K, Colour.Realises χ L K ∧
        (∑ f ∈ Icc 1 L, ∫ s, w f (Colour.initial f s) ∂(μ : Measure (ℕ → Fin k))) ≤
          ∑ f ∈ Icc 1 L, w f (Colour.initial f (K f)) :=
  proposition_2_1_colour (models_of_structure h) χ

theorem prop_2_1_density_of_structure (h : FactorTheorem) (A : Set ℕ) :
    ∃ μ : ProbabilityMeasure Sample,
      (∀ u : ℕ, 0 < u → MeasurePreserving (dilate u) (μ : Measure Sample) μ) ∧
      (∀ d : ℕ, 0 < d → (μ : Measure Sample).real (hit d) = banachLogDensity A) ∧
      ∀ (L : ℕ) (w : (f : ℕ) → Weights.Row f → ℝ),
        (∀ f ∈ Icc 1 L, ∀ y, 0 ≤ w f y) →
        (∑ f ∈ Icc 1 L, Weights.rowMax (w f)) ≤ 1 →
        let ρ := ∑ f ∈ Icc 1 L, ∫ x, w f (Weights.initialRow f x) ∂(μ : Measure Sample)
        0 < ρ → Many (ρ/4) (fun t => ∃ K : ℕ → Sample,
          Reads A L t K ∧ ρ/2 ≤ ∑ f ∈ Icc 1 L, w f (Weights.initialRow f (K f))) :=
  proposition_2_1_density (joining_of_structure h) A

theorem theorem_1_2_from_structure (h : FactorTheorem) {A : Set ℕ} {δ : ℝ} (ha : HasDensity A δ)
    (q : ℕ) (hq : 0 < q) (diag : Bool) (hδ : if diag then 1/2 < δ else 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop, Many η (Multipliers A diag q N η) :=
  theorem_1_2_shifts (joining_of_structure h) ha q hq diag hδ

theorem theorem_1_3_from_structure (h : FactorTheorem) {A : Set ℕ} {δ : ℝ}
    (ha : HasDensity A δ) (hδ : 1/3 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ H₀ : ℕ, 0 < H₀ ∧ ∀ H N : ℕ, H₀ ≤ H → H ≤ N →
      Many η (WeightedPairs A H N η) :=
  theorem_1_3_shifts (joining_of_structure h) ha hδ

theorem theorem_1_3_uniform_from_structure (h : FactorTheorem) {δ : ℝ} (hδ : 1/3 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ A : Set ℕ, HasDensity A δ → Many η (WeightedPairs A N N η) :=
  theorem_1_3_uniform_shifts (joining_of_structure h) hδ

end
end BLMS

/-!
# Surjectivity in a distal enveloping semigroup

Powers are closed up in the topology of pointwise convergence. Distality
makes every member injective. Each compact left ideal generated by a
single element contains an idempotent, which must therefore be the
identity.
-/
namespace BLMS.FactorOrbit

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]

/-- A pointwise limit of positive or zero powers of a distal homeomorphism
is onto, including limits along arbitrary nets. -/
theorem surjective_of_distal (S : Z ≃ₜ Z)
    (hd : ∀ x y : Z, x ≠ y → ∀ z : Z,
      (z,z) ∉ closure (Set.range fun n : ℕ => (S^[n] x,S^[n] y))) :
    ∀ P ∈ closure (Set.range (fun n : ℕ => (S : Z → Z)^[n])), Function.Surjective P := by
  let R := Set.range (fun n : ℕ => (S : Z → Z)^[n])
  let E := closure R
  have hinj (P : Z → Z) (hP : P ∈ E) : Function.Injective P := by
    intro x y hxy
    by_contra hne
    apply hd x y hne (P y)
    have hm : Set.MapsTo (fun g : Z → Z => (g x, g y)) R
        (Set.range fun n : ℕ => (S^[n] x,S^[n] y)) := by
      rintro _ ⟨n,rfl⟩
      exact ⟨n,rfl⟩
    have hv := hm.closure ((continuous_apply x).prodMk (continuous_apply y)) hP
    simpa only [hxy] using hv
  have hc (f : Z → Z) : Continuous (fun g : Z → Z => g ∘ f) :=
    continuous_pi fun x => continuous_apply (f x)
  have hcomp (f : Z → Z) (hf : f ∈ E) (g : Z → Z) (hg : g ∈ E) : f ∘ g ∈ E := by
    have hm : R ⊆ (fun u : Z → Z => u ∘ g) ⁻¹' E := by
      rintro _ ⟨n,rfl⟩
      have hn : Set.MapsTo (fun u : Z → Z => S^[n] ∘ u) R R := by
        rintro _ ⟨m,rfl⟩
        exact ⟨n+m,Function.iterate_add _ _ _⟩
      exact hn.closure (continuous_pi fun x =>
        (S.continuous.iterate n).comp (continuous_apply x)) hg
    exact closure_minimal hm (isClosed_closure.preimage (hc g)) hf
  intro P hP
  let I := (fun g : Z → Z => g ∘ P) '' E
  have hne : I.Nonempty := ⟨P ∘ P,P,hP,rfl⟩
  have hcompact : IsCompact I := isClosed_closure.isCompact.image (hc P)
  have hmul (f : Z → Z) (hf : f ∈ I) (g : Z → Z) (hg : g ∈ I) : f ∘ g ∈ I := by
    obtain ⟨u,hu,rfl⟩ := hf
    obtain ⟨v,hv,rfl⟩ := hg
    exact ⟨(u ∘ P) ∘ v,hcomp _ (hcomp _ hu _ hP) _ hv,rfl⟩
  let : Semigroup (Z → Z) := { mul := Function.comp, mul_assoc := fun _ _ _ => rfl }
  obtain ⟨m,hm,he⟩ := exists_idempotent_in_compact_subsemigroup hc I hne hcompact hmul
  obtain ⟨Q,hQ,rfl⟩ := hm
  have hleft (x : Z) : Q (P x) = x :=
    hinj _ (hcomp _ hQ _ hP) (congrFun he x)
  exact fun y => ⟨Q y,hinj Q hQ (hleft (Q y))⟩

end BLMS.FactorOrbit


namespace BLMS.FactorOrbit
open MeasureTheory

/-- A nested sequence of continuous factor maps separating points
determines a probability measure. Each finite cylinder is measurable
at a single stage, since all earlier projections factor through it. -/
theorem measure_limit {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [CompactSpace Z] [SecondCountableTopology Z] [TopologicalSpace.MetrizableSpace Z]
    {Y : ℕ → Type} [∀ i, TopologicalSpace (Y i)] [∀ i, MeasurableSpace (Y i)]
    [∀ i, BorelSpace (Y i)] [∀ i, CompactSpace (Y i)] [∀ i, SecondCountableTopology (Y i)]
    [∀ i, TopologicalSpace.MetrizableSpace (Y i)]
    (p : ∀ i, Z → Y i) (hp : ∀ i, Continuous (p i))
    (hsep : ∀ x y, (∀ i, p i x = p i y) → x = y)
    (hnest : ∀ i j : ℕ, i ≤ j → ∃ f : Y j → Y i, Continuous f ∧ ∀ x, f (p j x) = p i x)
    {μ ν : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (he : ∀ i, μ.map (p i) = ν.map (p i)) : μ = ν := by
  let P : Z → ∀ i, Y i := fun x i => p i x
  have hP : Continuous P := continuous_pi hp
  have hi : Function.Injective P := fun x y h => hsep x y (congrFun h)
  have emb := (hP.isClosedEmbedding hi).measurableEmbedding
  let C : Set (Set Z) := {s | ∃ i, ∃ t : Set (Y i), MeasurableSet t ∧ s = p i ⁻¹' t}
  have hgen : (inferInstance : MeasurableSpace Z) = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · have hm : Measurable[MeasurableSpace.generateFrom C] P := by
        refine @Measurable.of_eval Z ℕ Y (MeasurableSpace.generateFrom C) _ P ?_
        intro i t ht
        exact MeasurableSpace.measurableSet_generateFrom (s := C) ⟨i,t,ht,rfl⟩
      exact emb.comap_eq ▸ hm.comap_le
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨i,t,ht,rfl⟩
      exact ht.preimage (hp i).measurable
  have hpi : IsPiSystem C := by
    rintro _ ⟨i,s,hs,rfl⟩ _ ⟨j,t,ht,rfl⟩ _
    let k := max i j
    obtain ⟨f,hf,ef⟩ := hnest i k (le_max_left _ _)
    obtain ⟨g,hg,eg⟩ := hnest j k (le_max_right _ _)
    refine ⟨k,f ⁻¹' s ∩ g ⁻¹' t,(hs.preimage hf.measurable).inter (ht.preimage hg.measurable),?_⟩
    ext x
    simp only [Set.mem_preimage,Set.mem_inter_iff,ef,eg]
  have hu : Set.univ ∈ C := ⟨0,Set.univ,MeasurableSet.univ,rfl⟩
  apply Measure.ext_of_generateFrom_of_iUnion C (fun _ => Set.univ) hgen hpi
    (Set.iUnion_const _) (fun _ => hu) (fun _ => measure_ne_top _ _)
  rintro _ ⟨i,t,ht,rfl⟩
  rw [← Measure.map_apply (hp i).measurable ht,he i,
    Measure.map_apply (hp i).measurable ht]

end BLMS.FactorOrbit

namespace BLMS.FactorOrbit
open MeasureTheory ContinuousComparison
noncomputable section

namespace Inverse

variable {X W : Type} {r : ℕ}

/-- The same factor map acts on every coordinate of the two-parameter orbit. -/
def lift (r : ℕ) (p : X → W) (x : Space X r) : Space W r :=
  (p x.1, fun i => p (x.2.1 i), fun i => p (x.2.2 i))

lemma cts [TopologicalSpace X] [TopologicalSpace W] {p : X → W} (hp : Continuous p) :
    Continuous (lift r p) := by
  unfold lift
  fun_prop

lemma intertwine {T : X → X} {R : W → W} {p : X → W}
    (h : Function.Semiconj p T R) (a : ℕ) (d : Fin r → ℕ) :
    Function.Semiconj (lift r p) (first T a d) (first R a d) ∧
    Function.Semiconj (lift r p) (second T a d) (second R a d) := by
  constructor
  · exact fun x => Prod.ext (h.iterate_right a x.1)
      (Prod.ext rfl (funext fun i => h.iterate_right (d i) (x.2.2 i)))
  · exact fun x => Prod.ext rfl (Prod.ext
      (funext fun i => h.iterate_right (speeds a d i) (x.2.1 i))
      (funext fun i => h.iterate_right a (x.2.2 i)))

variable [MeasurableSpace X] [MeasurableSpace W]

lemma invariant {p : X → W} (hp : Measurable p)
    {U : X → X} {V : W → W} (hv : Measurable V) (h : Function.Semiconj p U V)
    {μ : ProbabilityMeasure X} (hu : MeasurePreserving U (μ : Measure X) μ) :
    MeasurePreserving V (μ.map p : Measure W) (μ.map p) := by
  refine ⟨hv, ?_⟩
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hv hp, ← h.comp_eq,
    ← Measure.map_map hp hu.measurable, hu.map_eq]

variable [TopologicalSpace X] [TopologicalSpace W] [BorelSpace X] [BorelSpace W]

lemma support {p : X → W} (hp : Continuous p) {U V : X → X} {F G : W → W}
    (hU : Function.Semiconj p U F) (hV : Function.Semiconj p V G)
    {μ : ProbabilityMeasure X} {x : X}
    (hs : (μ : Measure X) (closure (Set.range fun q : ℕ × ℕ => U^[q.1] (V^[q.2] x)))ᶜ = 0) :
    (μ.map p : Measure W) (closure (Set.range fun q : ℕ × ℕ => F^[q.1] (G^[q.2] (p x))))ᶜ = 0 := by
  have hm : Set.MapsTo p (Set.range fun q : ℕ × ℕ => U^[q.1] (V^[q.2] x))
      (Set.range fun q : ℕ × ℕ => F^[q.1] (G^[q.2] (p x))) := by
    rintro _ ⟨q,rfl⟩
    refine ⟨q, ?_⟩
    rw [hU.iterate_right q.1, hV.iterate_right q.2]
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hp.measurable
    isClosed_closure.measurableSet.compl]
  refine measure_mono_null ?_ hs
  exact fun _ hn hx => hn (hm.closure hp hx)

end Inverse

local instance (X : Type) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (n : ℕ) : BorelSpace (Fin n → X) :=
  Pi.borelSpace (X := fun _ : Fin n => X)

local instance (X : Type) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (n : ℕ) : BorelSpace (Space X n) :=
  Prod.borelSpace (α := X) (β := (Fin (n+1) → X) × (Fin n → X))

variable {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [CompactSpace Z] [SecondCountableTopology Z] [TopologicalSpace.MetrizableSpace Z]
    {Y : ℕ → Type} [∀ i, TopologicalSpace (Y i)] [∀ i, MeasurableSpace (Y i)]
    [∀ i, BorelSpace (Y i)] [∀ i, CompactSpace (Y i)] [∀ i, SecondCountableTopology (Y i)]
    [∀ i, TopologicalSpace.MetrizableSpace (Y i)]

/-- Unique ergodicity on the two-parameter orbit closures passes to
an inverse limit of compact systems. -/
theorem unique_limit (S : Z ≃ₜ Z) (R : ∀ i, Y i ≃ₜ Y i) (p : ∀ i, Z → Y i)
    (hp : ∀ i, Continuous (p i)) (hcomm : ∀ i x, p i (S x) = R i (p i x))
    (hsep : ∀ x y, (∀ i, p i x = p i y) → x = y)
    (hnest : ∀ i j : ℕ, i ≤ j → ∃ f : Y j → Y i, Continuous f ∧ ∀ x, f (p j x) = p i x)
    (hu : ∀ i z, UniqueOrbits (R i) z) (z : Z) : UniqueOrbits S z := by
  intro a D ha hD μ ν hμ hν hμ₁ hμ₂ hν₁ hν₂
  let d := fun i : Fin D.card => (D.equivFin.symm i).val - a
  let q := fun i => Inverse.lift D.card (p i)
  have hq (i : ℕ) : Continuous (q i) := Inverse.cts (hp i)
  have hs : ∀ x y, (∀ i, q i x = q i y) → x = y := by
    intro x y h
    refine Prod.ext (hsep _ _ (fun i => congrArg Prod.fst (h i))) (Prod.ext ?_ ?_)
    · exact funext fun j => hsep _ _ (fun i => congrArg (fun w => w.2.1 j) (h i))
    · exact funext fun j => hsep _ _ (fun i => congrArg (fun w => w.2.2 j) (h i))
  have hn : ∀ i j : ℕ, i ≤ j → ∃ f : Space (Y j) D.card → Space (Y i) D.card,
      Continuous f ∧ ∀ x, f (q j x) = q i x := by
    intro i j hij
    obtain ⟨f,hf,he⟩ := hnest i j hij
    refine ⟨Inverse.lift D.card f, Inverse.cts hf, fun x => ?_⟩
    exact Prod.ext (he x.1) (Prod.ext (funext fun k => he (x.2.1 k)) (funext fun k => he (x.2.2 k)))
  apply ProbabilityMeasure.toMeasure_injective
  refine measure_limit q hq hs hn (fun i => ?_)
  obtain ⟨h₁,h₂⟩ := Inverse.intertwine (show Function.Semiconj (p i) S (R i) from hcomm i) a d
  have hF : Continuous (first (R i) a d) := by unfold first; fun_prop
  have hG : Continuous (second (R i) a d) := by unfold second; fun_prop
  have he : μ.map (q i) = ν.map (q i) :=
    hu i (p i z) a D ha hD _ _
      (Inverse.support (hq i) h₁ h₂ hμ) (Inverse.support (hq i) h₁ h₂ hν)
      (Inverse.invariant (hq i).measurable hF.measurable h₁ hμ₁)
      (Inverse.invariant (hq i).measurable hG.measurable h₂ hμ₂)
      (Inverse.invariant (hq i).measurable hF.measurable h₁ hν₁)
      (Inverse.invariant (hq i).measurable hG.measurable h₂ hν₂)
  rw [← ProbabilityMeasure.toMeasure_map, ← ProbabilityMeasure.toMeasure_map, he]

end
end BLMS.FactorOrbit

/-!
# Distality and unique ergodicity in countable products

Distality is detected by a single coordinate. For the two commuting
translations we use all initial finite projections, which are nested and
separate points.
-/
namespace BLMS.FactorOrbit
open Topology MeasureTheory

/-- The homeomorphism on a product acts in each coordinate. -/
def prodHomeo {ι : Type} {Y : ι → Type} [∀ i, TopologicalSpace (Y i)]
    (R : ∀ i, Y i ≃ₜ Y i) : (∀ i, Y i) ≃ₜ (∀ i, Y i) where
  toFun x i := R i (x i)
  invFun x i := (R i).symm (x i)
  left_inv x := funext fun i => (R i).symm_apply_apply (x i)
  right_inv x := funext fun i => (R i).apply_symm_apply (x i)
  continuous_toFun := continuous_pi fun i => (R i).continuous.comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i => (R i).symm.continuous.comp (continuous_apply i)

theorem prodHomeo_iterate {ι : Type} {Y : ι → Type} [∀ i, TopologicalSpace (Y i)]
    (R : ∀ i, Y i ≃ₜ Y i) (n : ℕ) (x : ∀ i, Y i) (i : ι) :
    (prodHomeo R)^[n] x i = (R i)^[n] (x i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
    rfl

theorem prodHomeo_distal {ι : Type} {Y : ι → Type} [∀ i, TopologicalSpace (Y i)]
    (R : ∀ i, Y i ≃ₜ Y i)
    (hd : ∀ i, ∀ x y : Y i, x ≠ y → ∀ z : Y i,
      (z,z) ∉ closure (Set.range fun n : ℕ => ((R i)^[n] x,(R i)^[n] y))) :
    ∀ x y : (∀ i, Y i), x ≠ y → ∀ z : (∀ i, Y i),
      (z,z) ∉ closure (Set.range fun n : ℕ => ((prodHomeo R)^[n] x,(prodHomeo R)^[n] y)) := by
  intro x y hne z hz
  apply hne
  funext i
  by_contra hi
  apply hd i _ _ hi (z i)
  let p : (∀ i, Y i) × (∀ i, Y i) → Y i × Y i := fun w => (w.1 i,w.2 i)
  have hp : Continuous p :=
    ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)
  have hm : Set.MapsTo p
      (Set.range fun n : ℕ => ((prodHomeo R)^[n] x,(prodHomeo R)^[n] y))
      (Set.range fun n : ℕ => ((R i)^[n] (x i),(R i)^[n] (y i))) := by
    rintro _ ⟨n,rfl⟩
    exact ⟨n,Prod.ext (prodHomeo_iterate R n x i).symm (prodHomeo_iterate R n y i).symm⟩
  exact hm.closure hp hz

/-- The full product has surjective pointwise limits of powers and
uniquely ergodic two-parameter orbit closures, provided the individual
systems are distal and the finite products satisfy the orbit condition. -/
theorem product_limit {Y : ℕ → Type}
    [∀ i, TopologicalSpace (Y i)] [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    [∀ i, CompactSpace (Y i)] [∀ i, SecondCountableTopology (Y i)]
    [∀ i, TopologicalSpace.MetrizableSpace (Y i)]
    (R : ∀ i, Y i ≃ₜ Y i)
    (hd : ∀ i, ∀ x y : Y i, x ≠ y → ∀ z : Y i,
      (z,z) ∉ closure (Set.range fun n : ℕ => ((R i)^[n] x,(R i)^[n] y)))
    (hu : ∀ n : ℕ, ∀ z, UniqueOrbits (prodHomeo (fun i : Fin n => R i.val)) z) :
    (∀ P ∈ closure (Set.range (fun n : ℕ => (prodHomeo R : (∀ i, Y i) → (∀ i, Y i))^[n])),
      Function.Surjective P) ∧ (∀ z, UniqueOrbits (prodHomeo R) z) := by
  refine ⟨surjective_of_distal (prodHomeo R) (prodHomeo_distal R hd), ?_⟩
  let p (n : ℕ) (x : ∀ i, Y i) (i : Fin n) := x i.val
  refine unique_limit (prodHomeo R) (Y := fun n => ∀ i : Fin n, Y i.val)
    (fun n => prodHomeo (fun i : Fin n => R i.val)) p
    (fun n => continuous_pi fun i => continuous_apply i.val) (fun _ _ => rfl) ?_ ?_ hu
  · intro x y h
    exact funext fun n => congrFun (h (n+1)) (Fin.last n)
  · intro i j hij
    refine ⟨fun y t => y (Fin.castLE hij t), ?_, fun _ => rfl⟩
    exact continuous_pi fun t => continuous_apply (Fin.castLE hij t)

end BLMS.FactorOrbit

namespace BLMS.Joining
open MeasureTheory TopologicalSpace Weighted.HostKra BLMS.Endpoint
open scoped InnerProductSpace

/-- The countable family is chosen once for the measure, independently
of the bounded observable. It is dense among the given indicators in L². -/
theorem countable_tests {ι : Type} [Nonempty ι] (μ : Measure Symbolic)
    [IsProbabilityMeasure μ] (E : ι → Set Symbolic) (hE : ∀ i, MeasurableSet (E i)) :
    ∃ t : ℕ → ι, ∀ f : Weighted.HostKra.Obs Symbolic,
      (∀ n : ℕ, (∫ x in E (t n), f x ∂μ) = 0) → ∀ i, (∫ x in E i, f x ∂μ) = 0 := by
  let : SeparableSpace (Lp ℝ 2 μ) :=
    (ContinuousMap.toLp_denseRange ℝ μ (p := 2) ℝ (by simp)).separableSpace
      (ContinuousMap.toLp (E := ℝ) 2 μ ℝ).continuous
  let : SecondCountableTopology (Lp ℝ 2 μ) := UniformSpace.secondCountable_of_separable _
  let b (i : ι) : Obs Symbolic := ⟨(E i).indicator (fun _ => (1:ℝ)),
    measurable_const.indicator (hE i),fun x => by
      by_cases hx : x ∈ E i <;> simp [hx]⟩
  let p (i : ι) := vec μ (b i)
  let R := ↥(Set.range p)
  let : Nonempty R := ⟨Set.rangeFactorization p (Classical.arbitrary ι)⟩
  choose t ht using fun n => (denseSeq R n).property
  refine ⟨t,fun f hf i => ?_⟩
  have he (j : ι) : ⟪p j,vec μ f⟫_ℝ = ∫ x in E j, f x ∂μ := by
    unfold p
    rw [vec_inner, ← integral_indicator (hE j)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ E j <;> simp [b,hx]
  rw [← he i]
  have h : Continuous (fun r : R => ⟪r.val,vec μ f⟫_ℝ) :=
    continuous_subtypeVal.inner continuous_const
  refine (denseRange_denseSeq R).induction_on (p := fun r => ⟪r.val,vec μ f⟫_ℝ = 0)
    (Set.rangeFactorization p i) (isClosed_eq h continuous_const) ?_
  intro n
  rw [← ht n,he,hf]

end BLMS.Joining

/-!
# Conditional centering on the factor

The conditional distribution of the identity gives a version of the
conditional expectation of each indicator. Subtracting it leaves zero
integral on all inverse images of measurable sets.
-/
namespace BLMS.Joining
open MeasureTheory ProbabilityTheory Endpoint
noncomputable section

theorem residual_setIntegral {Z : Type} [MeasurableSpace Z]
    (μ : Measure Symbolic) [IsProbabilityMeasure μ] {p : Symbolic → Z}
    (hp : Measurable p) (E : Set Symbolic) (hE : IsClopen E)
    (B : Set Z) (hB : MeasurableSet B) :
    (∫ x in p ⁻¹' B, (Approx.residual hp (observation_unit E hE)
      (prob_unit μ p E hE)) x ∂μ) = 0 := by
  let f := E.indicator (fun _ => (1 : ℝ))
  let g := μ[f | MeasurableSpace.comap p (inferInstance : MeasurableSpace Z)]
  have hi : Integrable f μ := (integrable_const _).indicator hE.isClosed.measurableSet
  have hs : MeasurableSet[MeasurableSpace.comap p (inferInstance : MeasurableSpace Z)]
      (p ⁻¹' B) :=
    MeasurableSpace.measurableSet_comap.mpr ⟨B,hB,rfl⟩
  have he : (fun x => probOf μ p E (p x)) =ᵐ[μ] g :=
    condDistrib_ae_eq_condExp hp measurable_id hE.isClosed.measurableSet
  calc
    _ = ∫ x in p ⁻¹' B, f x - g x ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae he] with x hx
      exact congrArg (f x - ·) hx
    _ = 0 := by
      unfold g
      rw [integral_sub hi.integrableOn integrable_condExp.integrableOn,
        setIntegral_condExp hp.comap_le hi hs, sub_self]
end
end BLMS.Joining


/-! # From individual correlation tests to a characteristic factor -/
namespace BLMS.Joining
open Filter Finset MeasureTheory Topology Endpoint Weighted.HostKra FactorOrbit
open scoped Classical ENNReal
noncomputable section

/-- The family of factor maps need not be countable. -/
def Detection (μ : Measure Symbolic) [IsProbabilityMeasure μ] (k : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Nonempty ι) (Y : ι → Type)
    (_ : ∀ i, TopologicalSpace (Y i)) (_ : ∀ i, MeasurableSpace (Y i))
    (_ : ∀ i, BorelSpace (Y i)) (_ : ∀ i, CompactSpace (Y i))
    (_ : ∀ i, SecondCountableTopology (Y i)) (_ : ∀ i, TopologicalSpace.MetrizableSpace (Y i))
    (R : ∀ i, Y i ≃ₜ Y i) (q : ∀ i, Symbolic → Y i) (B : ∀ i, Set (Y i)),
    (∀ i, Measurable (q i)) ∧ (∀ i, MeasurableSet (B i)) ∧
    (∀ i, ∀ᵐ x ∂μ, q i (symbolicShift x) = R i (q i x)) ∧
    (∀ i, ∀ x y : Y i, x ≠ y → ∀ z : Y i,
      (z,z) ∉ closure (Set.range fun n : ℕ => ((R i)^[n] x,(R i)^[n] y))) ∧
    (∀ (n : ℕ) (t : Fin n → ι) z, FactorOrbit.UniqueOrbits
      (prodHomeo (fun i => R (t i))) z) ∧
    ∀ (T : Action μ), (∀ (n : ℕ) x, T.op n x = symbolicShift^[n] x) →
      ∀ f : Obs Symbolic, seminorm T k f ≠ 0 →
        ∃ i, (∫ x in (q i) ⁻¹' B i, f x ∂μ) ≠ 0

theorem factor_of_detection {μ : Measure Symbolic} [IsProbabilityMeasure μ] {k : ℕ}
    (h : Detection μ k) : FactorInput μ k := by
  obtain ⟨ι,hι,Y,ty,my,by',cy,sy,dy,R,q,B,hq,hB,he,hd,hu,hi⟩ := h
  obtain ⟨t,ht⟩ := countable_tests μ (fun i => q i ⁻¹' B i)
    (fun i => (hB i).preimage (hq i))
  let Z := ∀ n, Y (t n)
  let S := prodHomeo (fun n => R (t n))
  let p : Symbolic → Z := fun x n => q (t n) x
  have hp : Measurable p := Measurable.of_eval fun n => hq (t n)
  have equiv : ∀ᵐ x ∂μ, p (symbolicShift x) = S (p x) := by
    filter_upwards [ae_all_iff.mpr (fun n => he (t n))] with x hx
    exact funext hx
  have hchar : Characteristic μ hp k := by
    intro T hT E hE
    let f := Approx.residual hp (observation_unit E hE) (prob_unit μ p E hE)
    by_contra hne
    obtain ⟨i,hw⟩ := hi T hT f hne
    apply hw
    refine ht f (fun n => ?_) i
    exact residual_setIntegral μ hp E hE _ ((hB (t n)).preimage
      (show Measurable (fun z : Z => z n) from measurable_pi_apply n))
  obtain ⟨hs,huniq⟩ := product_limit (Y := fun n => Y (t n)) (fun n => R (t n))
    (fun n => hd (t n)) (fun n => hu n (fun i => t i.val))
  have hstd : StandardBorelSpace Z := by
    let _ := TopologicalSpace.metrizableSpaceMetric Z
    have : PolishSpace Z := by infer_instance
    infer_instance
  exact ⟨Z,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,hstd,S,p,hp,equiv,hchar,hs,huniq⟩

end
end BLMS.Joining

theorem BLMS.structure_of_detection
    (h : ∀ μ : MeasureTheory.ProbabilityMeasure BLMS.Endpoint.Symbolic,
      Ergodic BLMS.Endpoint.symbolicShift (μ : MeasureTheory.Measure BLMS.Endpoint.Symbolic) →
      ∀ k : ℕ, BLMS.Joining.Detection (μ : MeasureTheory.Measure BLMS.Endpoint.Symbolic) (k+2)) :
    BLMS.FactorTheorem :=
  fun μ he k => BLMS.Joining.factor_of_detection (h μ he k)

/-!
# Distality of nilpotent translations

If two points are proximal, the stabilizer of the first can move the
second arbitrarily close to it. A commutator argument then puts the
second point in the closure of the orbit of the first under each term
of the lower central series.
-/

namespace BLMS.FactorOrbit
open Filter Topology
open scoped commutatorElement

variable {G X : Type} [Group G] [Group.IsNilpotent G]
  [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [T2Space X]
  [MulAction G X] [ContinuousSMul G X]

omit [Group.IsNilpotent G] [T2Space X] in
private lemma stabilizer_approach (hop : ∀ x : X, IsOpenMap (fun g : G => g • x))
    (htrans : ∀ x y : X, ∃ g : G, g • x = y) (x y z : X)
    (hp : (z,z) ∈ closure (Set.range fun g : G => (g • x,g • y))) :
    ∀ W ∈ 𝓝 x, ∃ γ : G, γ • x = x ∧ γ • y ∈ W := by
  intro W hW
  obtain ⟨t,ht⟩ := htrans x z
  have hc : Continuous (fun p : G × X => p.1⁻¹ • p.2) :=
    continuous_fst.inv.smul continuous_snd
  have hpre : (fun p : G × X => p.1⁻¹ • p.2) ⁻¹' W ∈ 𝓝 (t,z) :=
    (hc.tendsto (t,z)) (by simpa only [← ht,inv_smul_smul] using hW)
  obtain ⟨U,hU,V,hV,hsub⟩ := mem_nhds_prod_iff.mp hpre
  have hUx := (hop x).image_mem_nhds hU
  rw [ht] at hUx
  obtain ⟨_,⟨hu,hv⟩,g,rfl⟩ := mem_closure_iff_nhds.mp hp _ (prod_mem_nhds hUx hV)
  obtain ⟨u,hu,he⟩ := hu
  refine ⟨u⁻¹ * g,?_,?_⟩
  · change u • x = g • x at he
    rw [mul_smul,← he,inv_smul_smul]
  · rw [mul_smul]
    exact hsub (a := (u,g • y)) ⟨hu,hv⟩

/-- A transitive nilpotent group action with open orbit maps is distal. -/
theorem nil_distal_action (hop : ∀ x : X, IsOpenMap (fun g : G => g • x))
    (htrans : ∀ x y : X, ∃ g : G, g • x = y) :
    ∀ x y : X, x ≠ y → ∀ z : X,
      (z,z) ∉ closure (Set.range fun g : G => (g • x,g • y)) := by
  intro x y hne z hp
  have hs := stabilizer_approach hop htrans x y z hp
  have lower (r : ℕ) :
      y ∈ closure ((fun g : G => g • x) '' (↑((⊤ : Subgroup G).lowerCentralSeries r) : Set G)) := by
    induction r with
    | zero =>
      obtain ⟨g,hg⟩ := htrans x y
      exact subset_closure ⟨g,by simp,hg⟩
    | succ r ih =>
      rw [mem_closure_iff_nhds]
      intro W hW
      have hc : Continuous (fun p : G × X => p.1⁻¹ • p.2) :=
        continuous_fst.inv.smul continuous_snd
      have hpre : (fun p : G × X => p.1⁻¹ • p.2) ⁻¹' W ∈ 𝓝 ((1 : G),y) :=
        (hc.tendsto (1,y)) (by simpa only [inv_one,one_smul] using hW)
      obtain ⟨U,hU,V,hV,hsub⟩ := mem_nhds_prod_iff.mp hpre
      obtain ⟨U',hsu,ho,hu'⟩ := mem_nhds_iff.mp hU
      have hUx := (hop x).image_mem_nhds (ho.mem_nhds hu')
      rw [one_smul] at hUx
      obtain ⟨γ,hx,hy⟩ := hs _ hUx
      have ht : (fun w : X => γ • w) ⁻¹' ((fun g : G => g • x) '' U') ∈ 𝓝 y :=
        ((continuous_const_smul γ).tendsto y) (((hop x) U' ho).mem_nhds hy)
      obtain ⟨_,⟨hv,hu⟩,g,hg,rfl⟩ := mem_closure_iff_nhds.mp ih _ (inter_mem hV ht)
      obtain ⟨u,hu,he⟩ := hu
      change u • x = γ • (g • x) at he
      have hm : ⁅g,γ⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (r+1) := by
        rw [Subgroup.lowerCentralSeries_succ]
        exact Subgroup.commutator_mem_commutator hg (Subgroup.mem_top γ)
      refine ⟨u⁻¹ • (g • x),hsub (a := (u,g • x)) ⟨hsu hu,hv⟩,u⁻¹ * ⁅g,γ⁆ * u,
        Subgroup.Normal.conj_mem' (inferInstance) _ hm _,?_⟩
      dsimp only
      rw [mul_smul,he,mul_smul,commutatorElement_def]
      simp only [mul_smul,inv_smul_smul,hx]
  have ht := lower (Group.nilpotencyClass G)
  rw [Subgroup.lowerCentralSeries_nilpotencyClass] at ht
  apply hne
  simpa [eq_comm] using ht

/-- Every translation in such an action has distal nonnegative iterates. -/
theorem nil_distal (hop : ∀ x : X, IsOpenMap (fun g : G => g • x))
    (htrans : ∀ x y : X, ∃ g : G, g • x = y) (S : X ≃ₜ X) (g : G)
    (hg : ∀ x, S x = g • x) :
    ∀ x y : X, x ≠ y → ∀ z : X,
      (z,z) ∉ closure (Set.range fun n : ℕ => (S^[n] x,S^[n] y)) := by
  intro x y hne z hp
  apply nil_distal_action hop htrans x y hne z
  refine closure_mono ?_ hp
  rintro _ ⟨n,rfl⟩
  exact ⟨g^n,by simp only [show (S : X → X) = (fun x => g • x) from funext hg,smul_iterate]⟩

end BLMS.FactorOrbit

namespace BLMS.ContinuousComparison
open MeasureTheory Finset Filter Topology
noncomputable section

variable {Z : Type} [TopologicalSpace Z] {r : ℕ}

/-- On the distinguished orbit, averages over translated squares converge
uniformly in the two offsets. -/
def UniformOrbit (S : Z → Z) (a : ℕ) (c : Fin r → ℕ) (z : Z) : Prop :=
  let U := first S a c
  let V := second S a c
  ∀ f : Space Z r → ℝ, Continuous f → ∃ L : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ i j : ℕ,
      |(∑ u ∈ range n, ∑ v ∈ range n, f (U^[u+i] (V^[v+j] (start z)))) / (n:ℝ)^2 - L| ≤ ε

private def squareMean {X : Type} (U V : X → X) (n : ℕ) (f : X → ℝ) (y : X) : ℝ :=
  (∑ u ∈ range n, ∑ v ∈ range n, f (U^[u] (V^[v] y))) / (n:ℝ)^2

private lemma orbit_integral {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] {U V : X → X} (hu : Continuous U) (hv : Continuous V)
    (hc : Function.Commute U V) (x : X) {f : X → ℝ} (hf : Continuous f) {L : ℝ}
    (hlim : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ i j : ℕ,
      |(∑ u ∈ range n, ∑ v ∈ range n, f (U^[u+i] (V^[v+j] x))) / (n:ℝ)^2 - L| ≤ ε)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hs : μ (closure (Set.range (fun p : ℕ × ℕ => U^[p.1] (V^[p.2] x))))ᶜ = 0)
    (hi : MeasurePreserving U μ μ) (hj : MeasurePreserving V μ μ) :
    (∫ y, f y ∂μ) = L := by
  by_contra hne
  have hpos := abs_pos.mpr (sub_ne_zero.mpr hne)
  let ε := |(∫ y, f y ∂μ) - L| / 2
  obtain ⟨N, hN⟩ := hlim ε (half_pos hpos)
  let n := N + 1
  have hn : 0 < n := Nat.succ_pos N
  have hh (u v : ℕ) : Continuous (fun y => f (U^[u] (V^[v] y))) :=
    hf.comp ((hu.iterate u).comp (hv.iterate v))
  have hrow (u : ℕ) : Continuous (fun y => ∑ v ∈ range n, f (U^[u] (V^[v] y))) :=
    continuous_finsetSum _ (fun v _ => hh u v)
  have hct : Continuous (squareMean U V n f) :=
    (continuous_finsetSum (range n) (fun u _ => hrow u)).div_const _
  -- The uniform estimate holds on the orbit and hence on its closure.
  have hb : ∀ᵐ y ∂μ, ‖squareMean U V n f y - L‖ ≤ ε := by
    have hall : ∀ᵐ y ∂μ, y ∈ closure (Set.range (fun p : ℕ × ℕ => U^[p.1] (V^[p.2] x))) :=
      ae_iff.mpr hs
    filter_upwards [hall] with y hy
    have hcl : IsClosed {w | ‖squareMean U V n f w - L‖ ≤ ε} :=
      isClosed_le ((hct.sub continuous_const).norm) continuous_const
    refine closure_minimal ?_ hcl hy
    rintro _ ⟨⟨i,j⟩,rfl⟩
    change ‖squareMean U V n f (U^[i] (V^[j] x)) - L‖ ≤ ε
    have he (u v : ℕ) :
        U^[u] (V^[v] (U^[i] (V^[j] x))) = U^[u+i] (V^[v+j] x) := by
      rw [Function.iterate_add_apply U, Function.iterate_add_apply V,
        (hc.iterate_iterate i v) (V^[j] x)]
    simp only [Real.norm_eq_abs, squareMean, he]
    exact hN n (Nat.le_succ N) i j
  -- Invariance fixes the integral of each summand.
  have hval (u v : ℕ) : (∫ y, f (U^[u] (V^[v] y)) ∂μ) = ∫ y, f y ∂μ := by
    have hpres := (hi.iterate u).comp (hj.iterate v)
    have val := integral_map (μ := μ) hpres.measurable.aemeasurable hf.aestronglyMeasurable
    rw [hpres.map_eq] at val
    exact val.symm
  have hval' (u : ℕ) : (∫ y, ∑ v ∈ range n, f (U^[u] (V^[v] y)) ∂μ) =
      (n:ℝ) * ∫ y, f y ∂μ := by
    rw [integral_finsetSum _ (fun v _ =>
      (hh u v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp only [hval, sum_const, card_range, nsmul_eq_mul]
  have hav : (∫ y, squareMean U V n f y ∂μ) = ∫ y, f y ∂μ := by
    unfold squareMean
    rw [integral_div, integral_finsetSum _ (fun u _ =>
      (hrow u).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp only [hval', sum_const, card_range, nsmul_eq_mul]
    field_simp
  have hle := norm_integral_le_of_norm_le_const hb
  rw [integral_sub (hct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const L), hav, integral_const, probReal_univ, one_smul, mul_one,
      Real.norm_eq_abs] at hle
  exact (not_le.mpr (half_lt_self hpos)) hle

variable [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z] [SecondCountableTopology Z]
  [TopologicalSpace.MetrizableSpace Z]

/-- Uniform convergence over translated squares determines the integral of
every continuous function under any invariant law on the orbit closure. -/
theorem unique_of_uniform (S : Z → Z) (hs : Continuous S) (a : ℕ) (c : Fin r → ℕ)
    (z : Z) (h : UniformOrbit S a c z) : UniqueOnOrbit S a c z := by
  have hu : Continuous (first S a c) := by unfold first; fun_prop
  have hv : Continuous (second S a c) := by unfold second; fun_prop
  intro μ ν hm hn hmi hmj hni hnj
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  obtain ⟨L, hL⟩ := h f f.continuous
  have he := orbit_integral hu hv (comm S a c) (start z) f.continuous hL
  exact (he μ hm hmi hmj).trans (he ν hn hni hnj).symm

end
end BLMS.ContinuousComparison


/-! # The two classical inputs in terms of nilrotations -/
namespace BLMS
open Filter Finset MeasureTheory Topology Endpoint Weighted.HostKra FactorOrbit
open scoped Classical Manifold ContDiff
noncomputable section

/-- Translation on a homogeneous space of a finite-dimensional nilpotent
Lie group with discrete stabilizers. Compactness of the space is required
at the points where this predicate is used. -/
def Nilrotation {Y : Type} [TopologicalSpace Y] (S : Y ≃ₜ Y) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Group.IsNilpotent G)
    (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : T2Space G)
    (_ : SecondCountableTopology G) (d : ℕ)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) G)
    (_ : LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ G)
    (_ : MulAction G Y) (_ : ContinuousSMul G Y) (g : G),
    (∀ x : Y, IsOpenMap (fun u : G => u • x)) ∧
    (∀ x y : Y, ∃ u : G, u • x = y) ∧
    (∀ x : Y, IsDiscrete {u : G | u • x = x}) ∧
    ∀ x, S x = g • x

/-- The inverse implication needed from the structure theorem.
The order of the nilsystem can be left unspecified here. -/
def HostKraInverse : Prop :=
  ∀ μ : ProbabilityMeasure Symbolic, Ergodic symbolicShift (μ : Measure Symbolic) →
    ∀ (T : Action (μ : Measure Symbolic)), (∀ (n : ℕ) x, T.op n x = symbolicShift^[n] x) →
    ∀ (k : ℕ) (f : Obs Symbolic), seminorm T (k+2) f ≠ 0 →
      ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : MeasurableSpace Y) (_ : BorelSpace Y)
        (_ : CompactSpace Y) (_ : SecondCountableTopology Y) (_ : TopologicalSpace.MetrizableSpace Y)
        (S : Y ≃ₜ Y) (p : Symbolic → Y) (B : Set Y),
        Nilrotation S ∧ Measurable p ∧ MeasurableSet B ∧
        (∀ᵐ x ∂(μ : Measure Symbolic), p (symbolicShift x) = S (p x)) ∧
        (∫ x in p ⁻¹' B, f x ∂(μ : Measure Symbolic)) ≠ 0

/-- Only square intervals of equal length and nonnegative starting
points are required from the orbit theorem for commuting translations. -/
def NilOrbitTheorem : Prop :=
  ∀ (n : ℕ) (Y : Fin n → Type) [∀ i, TopologicalSpace (Y i)]
    [∀ i, CompactSpace (Y i)] [∀ i, SecondCountableTopology (Y i)]
    [∀ i, TopologicalSpace.MetrizableSpace (Y i)]
    (R : ∀ i, Y i ≃ₜ Y i), (∀ i, Nilrotation (R i)) →
    ∀ (r a : ℕ) (c : Fin r → ℕ) (z : ∀ i, Y i),
      ContinuousComparison.UniformOrbit (prodHomeo R) a c z


theorem detection_of_nilrotations (h : HostKraInverse) (ho : NilOrbitTheorem)
    (μ : ProbabilityMeasure Symbolic) (he : Ergodic symbolicShift (μ : Measure Symbolic))
    (k : ℕ) : Joining.Detection (μ : Measure Symbolic) (k+2) := by
  let ι := {w : Action (μ : Measure Symbolic) × Obs Symbolic //
    (∀ (n : ℕ) x, w.1.op n x = symbolicShift^[n] x) ∧ seminorm w.1 (k+2) w.2 ≠ 0}
  have hι : Nonempty ι := by
    obtain ⟨T,hT⟩ := Joining.action_exists μ he.toMeasurePreserving
    let f : Obs Symbolic := ⟨fun _ => 1,measurable_const,by simp⟩
    refine ⟨⟨(T,f),hT,?_⟩⟩
    intro hz
    have hz' := seminorm_null_of_le T (show 2 ≤ k+2 by omega) f hz
    have hbad := orthogonal_periodic T 1 one_pos f hz' f (fun _ => ae_of_all _ fun _ => rfl)
    simp [f] at hbad
  choose Y ty my by' cy sy dy S p B hn hp hB hcomm htest using
    (fun i : ι => h μ he i.val.1 i.property.1 k i.val.2 i.property.2)
  refine ⟨ι,hι,Y,ty,my,by',cy,sy,dy,S,p,B,hp,hB,hcomm,?_,?_,?_⟩
  · intro i
    obtain ⟨G,gG,nG,tG,cG,sepG,scG,d,ch,lie,act,cont,g,hop,htr,_,hg⟩ := hn i
    exact nil_distal hop htr (S i) g hg
  · intro n t z a D _ _
    exact ContinuousComparison.unique_of_uniform _ (prodHomeo (fun i => S (t i))).continuous
      a _ z (ho n (fun i => Y (t i)) (fun i => S (t i)) (fun i => hn (t i)) D.card a _ z)
  · intro T hT f hf
    let i : ι := ⟨(T,f),hT,hf⟩
    exact ⟨i,htest i⟩

theorem factor_of_nilrotations (h : HostKraInverse) (ho : NilOrbitTheorem) :
    FactorTheorem :=
  structure_of_detection (detection_of_nilrotations h ho)

end
end BLMS


namespace BLMS
open Filter Finset MeasureTheory Topology Endpoint
open scoped Classical
noncomputable section

/-- Both positive-density conclusions, with no assumption on the
existence of the logarithmic limit and with both classical inputs shown. -/
theorem density_results_of_nilrotations (h : HostKraInverse) (ho : NilOrbitTheorem)
    (A : Set ℕ) :
    (∀ q : ℕ, 0 < q → ∀ diag : Bool,
      (if diag then 1/2 < banachLogDensity A else 0 < banachLogDensity A) →
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop, Many η (Multipliers A diag q N η)) ∧
    (1/3 < banachLogDensity A →
      ∃ η : ℝ, 0 < η ∧ ∃ H₀ : ℕ, 0 < H₀ ∧ ∀ H N : ℕ, H₀ ≤ H → H ≤ N →
        Many η (WeightedPairs A H N η)) := by
  have hf := factor_of_nilrotations h ho
  exact ⟨theorem_1_2_from_structure hf (hasDensity_banachLogDensity A),
    theorem_1_3_from_structure hf (hasDensity_banachLogDensity A)⟩

theorem square_of_nilrotations (h : HostKraInverse) (ho : NilOrbitTheorem) {δ : ℝ}
    (hδ : 1/3 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ A : Set ℕ, banachLogDensity A = δ → Many η (WeightedPairs A N N η) := by
  obtain ⟨η,hη,N₀,hN₀,hA⟩ := theorem_1_3_uniform_from_structure (factor_of_nilrotations h ho) hδ
  refine ⟨η,hη,N₀,hN₀,?_⟩
  intro N hN A ha
  exact hA N hN A (ha ▸ hasDensity_banachLogDensity A)

end
end BLMS

/-! # Comparing ordinary and Banach logarithmic densities -/
namespace BLMS
open Finset Filter Topology Endpoint
open scoped Classical
noncomputable section

def sparseWindows : Set ℕ :=
  {n | ∃ j : ℕ, 2^(j^3) ≤ n ∧ n ≤ j * 2^(j^3)}

/-- The intervals in the introduction start at j = 2. -/
def sparseTail : Set ℕ :=
  {n | ∃ j : ℕ, 2 ≤ j ∧ 2^(j^3) ≤ n ∧ n ≤ j * 2^(j^3)}

private lemma sparse_mono : Monotone (fun j : ℕ => (2:ℕ)^(j^3)) :=
  fun _ _ hij => Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hij 3)

private lemma sparse_bracket {K N : ℕ} (hN : 2^(K^3) ≤ N) :
    ∃ k : ℕ, K ≤ k ∧ 2^(k^3) ≤ N ∧ N < 2^((k+1)^3) := by
  have ex : ∃ k : ℕ, N < 2^((k+1)^3) := by
    refine ⟨N, Nat.lt_two_pow_self.trans_le ?_⟩
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    exact (Nat.le_succ N).trans (Nat.le_self_pow (by decide) (N+1))
  let k := Nat.find ex
  have hu : N < 2^((k+1)^3) := Nat.find_spec ex
  have hlo : K ≤ k := by
    by_contra! hh
    exact hu.not_ge ((sparse_mono hh).trans hN)
  refine ⟨k,hlo,?_,hu⟩
  by_cases hk : k = 0
  · exact (sparse_mono (show k ≤ K by omega)).trans hN
  · have h := Nat.find_min ex (show k-1 < k by omega)
    change ¬N < 2^((k-1+1)^3) at h
    rw [Nat.sub_add_cancel (by omega)] at h
    exact le_of_not_gt h

/-- Each of the first k blocks contributes at most its index. -/
private lemma sparse_mass {A : Set ℕ} (ha : A ⊆ sparseWindows) {k N : ℕ}
    (hN : N < 2^((k+1)^3)) : blockMass A 1 N ≤ (k:ℝ)^2 := by
  let B (j : ℕ) := 2^(j^3)
  let p (n j : ℕ) : ℝ := if n ≤ j * B j then (B j : ℝ)⁻¹ else 0
  have hp (n j : ℕ) : 0 ≤ p n j := by unfold p; split <;> positivity
  have hsum (j : ℕ) : (∑ n ∈ Icc 1 N, p n j) ≤ (j:ℝ) := by
    have hj : 0 < (B j : ℝ) := by unfold B; positivity
    have hsub : (Icc 1 N).filter (fun n => n ≤ j*B j) ⊆ Icc 1 (j*B j) := by
      intro n hn
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
      exact mem_Icc.mpr ⟨(mem_Icc.mp h₁).1,h₂⟩
    unfold p
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub))
      (inv_nonneg.mpr hj.le)).trans ?_
    rw [Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul,mul_assoc,mul_inv_cancel₀ hj.ne',mul_one]
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ∑ j ∈ Icc 1 k, p n j := by
      unfold blockMass
      refine sum_le_sum fun n hn => ?_
      split
      · next h =>
        obtain ⟨j,hlo,hhi⟩ := ha h
        obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
        have hj : 1 ≤ j := by
          by_contra! hh
          rw [show j = 0 by omega,zero_mul] at hhi
          omega
        have hjk : j ≤ k := by
          by_contra! hh
          exact hN.not_ge ((sparse_mono hh).trans (hlo.trans hn₂))
        refine le_trans ?_ (single_le_sum (f := p n) (fun i _ => hp n i)
          (mem_Icc.mpr ⟨hj,hjk⟩))
        unfold p
        rw [ite_eq_left (show n ≤ j * B j from hhi)]
        exact inv_anti₀ (by unfold B; positivity) (by exact_mod_cast hlo)
      · exact sum_nonneg fun j _ => hp n j
    _ = ∑ j ∈ Icc 1 k, ∑ n ∈ Icc 1 N, p n j := sum_comm
    _ ≤ ∑ _j ∈ Icc 1 k, (k:ℝ) :=
      sum_le_sum fun j hj => (hsum j).trans (by exact_mod_cast (mem_Icc.mp hj).2)
    _ = _ := by simp [Nat.card_Icc,sq]

private theorem sparse_limit {A : Set ℕ} (ha : A ⊆ sparseWindows) :
    Tendsto (fun N : ℕ => blockMass A 1 N / Real.log N) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro l hl
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    have hmass : 0 ≤ blockMass A 1 N := sum_nonneg (fun _ _ => by split <;> positivity)
    exact hl.trans_le (div_nonneg hmass (Real.log_nonneg (by exact_mod_cast hN)))
  intro ε hε
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨K,hK⟩ := exists_nat_gt (1 / (ε * Real.log 2))
  filter_upwards [eventually_ge_atTop (2^((K+1)^3) : ℕ)] with N hN
  obtain ⟨k,hk,hlo,hhi⟩ := sparse_bracket hN
  have hk' : 0 < k := by omega
  have hl : (k:ℝ)^3 * Real.log 2 ≤ Real.log N := by
    have h := Real.log_le_log (by positivity : 0 < (2:ℝ)^(k^3))
      (by exact_mod_cast hlo : (2:ℝ)^(k^3) ≤ (N:ℝ))
    rwa [Real.log_pow,Nat.cast_pow] at h
  have hpos : 0 < Real.log N := lt_of_lt_of_le (by positivity) hl
  have hh : 1 / (ε * Real.log 2) < (k:ℝ) := hK.trans_le (by exact_mod_cast (show K ≤ k by omega))
  rw [div_lt_iff₀ hpos]
  refine (sparse_mass ha hhi).trans_lt (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hl hε.le))
  have h := mul_lt_mul_of_pos_right ((div_lt_iff₀ (mul_pos hε h2)).mp hh)
    (by positivity : 0 < (k:ℝ)^2)
  linarith

theorem sparse_ordinary :
    Tendsto (fun N : ℕ => blockMass sparseWindows 1 N / Real.log N) atTop (𝓝 0) :=
  sparse_limit (Set.Subset.refl _)

theorem sparse_tail_ordinary :
    Tendsto (fun N : ℕ => blockMass sparseTail 1 N / Real.log N) atTop (𝓝 0) := by
  apply sparse_limit
  rintro n ⟨j,_,h⟩
  exact ⟨j,h⟩

end
end BLMS

/-!
# Upper logarithmic density and Banach logarithmic density

The initial interval is one of the admissible windows. Conversely, full
windows of every integral ratio imply Banach logarithmic density one.
-/
namespace BLMS
open Filter Topology Finset Endpoint
open scoped Classical
noncomputable section

theorem upper_log_le (A : Set ℕ) :
    Filter.limsup (fun N : ℕ => blockMass A 1 N / Real.log N) atTop ≤ banachLogDensity A := by
  have ht : Tendsto (windows A) atTop (𝓝 (banachLogDensity A)) :=
    hasDensity_banachLogDensity A
  refine (limsup_le_limsup ?_ ?_ ht.isBoundedUnder_le).trans_eq ht.limsup_eq
  · filter_upwards [eventually_gt_atTop 1] with N hN
    have hp : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
    apply (div_le_iff₀ hp).mpr
    simpa only [one_mul] using LogDensity.interval_le A (M := 1) one_pos hN
  · refine isCoboundedUnder_le_of_eventually_le _ (x := 0) ?_
    filter_upwards [eventually_gt_atTop 1] with N hN
    have hp : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
    exact div_nonneg (sum_nonneg fun i _ => by split <;> positivity) hp.le

theorem full_windows_density (A : Set ℕ)
    (h : ∀ R : ℕ, 2 ≤ R → ∃ M : ℕ, 0 < M ∧ ∀ n ∈ Icc M (M*R), n ∈ A) :
    banachLogDensity A = 1 := by
  refine le_antisymm (banachLogDensity_bounds A).2 ?_
  have hg : Tendsto (fun R : ℕ => Real.log R) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun R : ℕ => 1 - 1 / Real.log R) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.div_atTop hg : Tendsto
      (fun R : ℕ => 1 / Real.log R) atTop (𝓝 0)).const_sub 1
  refine le_of_tendsto_of_tendsto ht (hasDensity_banachLogDensity A) ?_
  filter_upwards [eventually_ge_atTop 2] with R hR
  obtain ⟨M,hM,hA⟩ := h R hR
  have hp : 0 < Real.log R := Real.log_pos (by exact_mod_cast (show 1 < R from hR))
  have hr : 0 < R := by omega
  have hm : blockMass A M (M*R) = ∑ n ∈ Icc M (M*R), (n:ℝ)⁻¹ :=
    sum_congr rfl fun n hn => ite_eq_left (hA n hn)
  have hl := (log_bounds hM (Nat.le_mul_of_pos_right M hr)).1
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity), ← hm] at hl
  apply le_of_mul_le_mul_right _ hp
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
  exact le_trans (by linarith only [hl]) (LogDensity.interval_le A hM hR)

theorem sparse_banach : banachLogDensity sparseWindows = 1 := by
  refine full_windows_density _ fun R _ => ⟨2^(R^3),by positivity,?_⟩
  intro n hn
  obtain ⟨hl,hr⟩ := mem_Icc.mp hn
  exact ⟨R,hl,by rwa [mul_comm] at hr⟩

theorem sparse_tail_banach : banachLogDensity sparseTail = 1 := by
  refine full_windows_density _ fun R hR => ⟨2^(R^3),by positivity,?_⟩
  intro n hn
  obtain ⟨hl,hr⟩ := mem_Icc.mp hn
  exact ⟨R,hR,hl,by rwa [mul_comm] at hr⟩

end
end BLMS

namespace BLMS
open Endpoint Filter Topology

/-- The strict inequality in the introduction, for the specified
union of intervals with the index starting at two. -/
theorem strict_log_example :
    Tendsto (fun N : ℕ => blockMass sparseTail 1 N / Real.log N) atTop (𝓝 0) ∧
    banachLogDensity sparseTail = 1 ∧
    limsup (fun N : ℕ => blockMass sparseTail 1 N / Real.log N) atTop <
      banachLogDensity sparseTail := by
  refine ⟨sparse_tail_ordinary, sparse_tail_banach, ?_⟩
  rw [sparse_tail_ordinary.limsup_eq, sparse_tail_banach]
  norm_num

end BLMS
