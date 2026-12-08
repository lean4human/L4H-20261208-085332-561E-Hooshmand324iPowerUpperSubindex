import Target
import Mathlib.Order.Zorn
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

open scoped BigOperators

private def differences {G : Type} [Sub G] (A : Set G) : Set G :=
  {d | ∃ a ∈ A, ∃ a' ∈ A, a - a' = d}

private theorem direct_iff_avoids {G : Type} [AddCommGroup G] {A B : Set G} :
    hooshmandDirectAdd A B ↔
      ∀ b ∈ B, ∀ c ∈ B, b - c ∈ differences A → b = c := by
  constructor
  · intro direct b hb c hc ⟨a, ha, a', ha', heq⟩
    have sums : a' + b = a + c := by
      rw [sub_eq_iff_eq_add.mp heq.symm]
      abel
    have pairs := direct (a₁ := (⟨a', ha'⟩, ⟨b, hb⟩))
      (a₂ := (⟨a, ha⟩, ⟨c, hc⟩)) sums
    exact congrArg (fun p : A × B => (p.2 : G)) pairs
  · intro avoids p q heq
    have sums : (p.1 : G) + (p.2 : G) = (q.1 : G) + (q.2 : G) := heq
    have hd : (q.1 : G) - (p.1 : G) = (p.2 : G) - (q.2 : G) := by
      rw [sub_eq_sub_iff_add_eq_add]
      simpa [add_comm] using sums.symm
    have hb := avoids _ p.2.property _ q.2.property
      ⟨q.1, q.1.property, p.1, p.1.property, hd⟩
    exact Prod.ext (Subtype.ext (add_right_cancel (hb ▸ sums))) (Subtype.ext hb)

private theorem extend_subfactor {G : Type} [AddCommGroup G] {A B : Set G}
    (hB : hooshmandDirectAdd A B) :
    ∃ C : Set G, B ⊆ C ∧ hooshmandRightSubfactor A C := by
  obtain ⟨C, hBC, hC⟩ := zorn_subset_nonempty {C : Set G | hooshmandDirectAdd A C}
    (fun chain hs hchain _ => by
      refine ⟨⋃₀ chain, direct_iff_avoids.mpr ?_, fun C hC => Set.subset_sUnion_of_mem hC⟩
      intro b hb c hc hd
      obtain ⟨U, hU, hbU⟩ := Set.mem_sUnion.mp hb
      obtain ⟨V, hV, hcV⟩ := Set.mem_sUnion.mp hc
      rcases hchain.total hU hV with hUV | hVU
      · exact direct_iff_avoids.mp (hs hV) _ (hUV hbU) _ hcV hd
      · exact direct_iff_avoids.mp (hs hU) _ hbU _ (hVU hcV) hd)
    B hB
  exact ⟨C, hBC, hC.1, fun _ hCD hD => hC.2 hD hCD⟩

private theorem difference_neg {G : Type} [AddCommGroup G] {A : Set G} {d : G}
    (hd : d ∈ differences A) : -d ∈ differences A := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hd
  exact ⟨b, hb, a, ha, (neg_sub a b).symm⟩

private theorem subfactor_iff_direct_cover {G : Type} [AddCommGroup G] {A B : Set G} (hA : A.Nonempty) :
    hooshmandRightSubfactor A B ↔
      hooshmandDirectAdd A B ∧ ∀ x : G, ∃ b ∈ B, x - b ∈ differences A := by
  constructor
  · rintro ⟨direct, maximal⟩
    refine ⟨direct, fun x => ?_⟩
    by_contra! h
    have hx : x ∉ B := by
      intro hx
      obtain ⟨a, ha⟩ := hA
      exact h x hx ⟨a, ha, a, ha, by simp⟩
    apply hx
    apply maximal (Set.subset_insert x B) _ (Set.mem_insert x B)
    apply direct_iff_avoids.mpr
    intro b hb c hc hd
    rcases Set.mem_insert_iff.mp hb with rfl | hbB
    · rcases Set.mem_insert_iff.mp hc with rfl | hcB
      · rfl
      · exact (h c hcB hd).elim
    · rcases Set.mem_insert_iff.mp hc with rfl | hcB
      · exact (h b hbB (by simpa using difference_neg hd)).elim
      · exact direct_iff_avoids.mp direct b hbB c hcB hd
  · rintro ⟨direct, covers⟩
    refine ⟨direct, fun C hBC hC x hxC => ?_⟩
    obtain ⟨b, hb, hd⟩ := covers x
    rw [direct_iff_avoids.mp hC x hxC b (hBC hb) hd]
    exact hb

private theorem subfactor_card_le {A : Set ℤ} {c : Cardinal}
    (h : ∀ B : Set ℤ, hooshmandRightSubfactor A B → Cardinal.mk B ≤ c) :
    hooshmandUpperSubindex A ≤ c :=
  csSup_le' (by rintro _ ⟨B, hB, rfl⟩; exact h B hB)

private theorem card_le_upper_of_direct {A B : Set ℤ} (hB : hooshmandDirectAdd A B) :
    Cardinal.mk B ≤ hooshmandUpperSubindex A := by
  obtain ⟨C, hBC, hC⟩ := extend_subfactor hB
  have bounded : BddAbove {c : Cardinal | ∃ D : Set ℤ,
      hooshmandRightSubfactor A D ∧ c = Cardinal.mk D} := by
    refine ⟨Cardinal.aleph0, ?_⟩
    rintro _ ⟨D, _, rfl⟩
    exact Cardinal.mk_le_aleph0
  exact (Cardinal.mk_le_mk_of_subset hBC).trans (le_csSup bounded ⟨C, hC, rfl⟩)

private theorem upper_eq_of_fin_direct {A : Set ℤ} (n : ℕ) (f : Fin n → ℤ)
    (hf : Function.Injective f) (hpack : hooshmandDirectAdd A (Set.range f))
    (hbound : ∀ B : Set ℤ, hooshmandDirectAdd A B → Cardinal.mk B ≤ n) :
    hooshmandUpperSubindex A = n := by
  apply le_antisymm (subfactor_card_le fun B h => hbound B h.1)
  simpa using card_le_upper_of_direct hpack |>.trans' (by
    rw [← Cardinal.mk_fin n]
    exact Cardinal.mk_le_of_injective (Set.rangeFactorization_injective.mpr hf))

private theorem power_nonempty (k : ℕ) : (hooshmandPowerSet k).Nonempty :=
  ⟨_, ⟨0, rfl⟩⟩

private theorem differences_one : differences (hooshmandPowerSet 1) = Set.univ := by
  ext d
  simp only [Set.mem_univ, iff_true]
  rcases le_total 0 d with h | h
  · refine ⟨d, ?_, 0, ⟨0, by simp⟩, by simp⟩
    exact ⟨d.toNat, by simpa using Int.toNat_of_nonneg h⟩
  · refine ⟨0, ⟨0, by simp⟩, -d, ?_, by simp⟩
    exact ⟨(-d).toNat, by simpa using Int.toNat_of_nonneg (neg_nonneg.mpr h)⟩

private theorem upper_one : hooshmandUpperSubindex (hooshmandPowerSet 1) = 1 := by
  let f : Fin 1 → ℤ := fun _ => 0
  change hooshmandUpperSubindex (hooshmandPowerSet 1) = (1 : ℕ)
  refine upper_eq_of_fin_direct 1 f (fun _ _ _ => Subsingleton.elim _ _) ?_ ?_
  · apply direct_iff_avoids.mpr
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _
    rfl
  · intro B hB
    rw [← Cardinal.mk_fin]
    refine Cardinal.mk_le_of_injective (f := fun _ : B => (0 : Fin 1)) ?_
    intro b c _
    exact Subtype.ext (direct_iff_avoids.mp hB _ b.property _ c.property
      (by simp [differences_one]))

private theorem square_neg_base (x : ℤ) :
    x ^ 2 ∈ hooshmandPowerSet 2 := by
  refine ⟨x.natAbs, ?_⟩
  change (x.natAbs : ℤ) ^ 2 = x ^ 2
  obtain h | h := le_total 0 x
  · rw [Int.natAbs_of_nonneg h]
  · have habs : (x.natAbs : ℤ) = -x := by
      rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (neg_nonneg.mpr h)]
    rw [habs]
    ring

private theorem differences_two (d : ℤ) :
    d ∈ differences (hooshmandPowerSet 2) ↔ d % 4 ≠ 2 := by
  constructor
  · rintro ⟨a, ⟨m, rfl⟩, b, ⟨n, rfl⟩, rfl⟩
    change ((m : ℤ)^2 - (n : ℤ)^2) % 4 ≠ 2
    have sq (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
      rw [pow_two, Int.mul_emod]
      have hlo : 0 ≤ x % 4 := Int.emod_nonneg _ (by decide)
      have hhi : x % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
      generalize x % 4 = r at hlo hhi ⊢
      interval_cases r <;> decide
    have sm := sq (m : ℤ)
    have sn := sq (n : ℤ)
    rw [Int.sub_emod]
    omega
  · intro h
    by_cases hodd : d % 2 = 1
    · refine ⟨(d / 2 + 1)^2, square_neg_base _, (d / 2)^2, square_neg_base _, ?_⟩
      have : d = 2 * (d / 2) + 1 := by omega
      linarith only [show (d/2+1)^2 - (d/2)^2 = 2*(d/2)+1 by ring, this]
    · have hfour : d % 4 = 0 := by omega
      refine ⟨(d / 4 + 1)^2, square_neg_base _, (d / 4 - 1)^2, square_neg_base _, ?_⟩
      have : d = 4 * (d / 4) := by omega
      linarith only [show (d/4+1)^2 - (d/4-1)^2 = 4*(d/4) by ring, this]

private theorem upper_two : hooshmandUpperSubindex (hooshmandPowerSet 2) = 2 := by
  let f : Fin 2 → ℤ := fun i => 2 * (i.val : ℤ)
  have hf : Function.Injective f := by
    intro i j h
    apply Fin.ext
    change 2 * (i.val : ℤ) = 2 * (j.val : ℤ) at h
    omega
  change hooshmandUpperSubindex (hooshmandPowerSet 2) = (2 : ℕ)
  refine upper_eq_of_fin_direct 2 f hf ?_ ?_
  · apply direct_iff_avoids.mpr
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hd
    rw [differences_two] at hd
    change (2 * (i.val : ℤ) - 2 * (j.val : ℤ)) % 4 ≠ 2 at hd
    have hi := i.isLt
    have hj := j.isLt
    congr 1
    exact Fin.ext (by omega)
  · intro B hB
    let code (b : B) : Fin 2 := ⟨((b : ℤ) / 2 % 2).toNat, by omega⟩
    rw [← Cardinal.mk_fin]
    refine Cardinal.mk_le_of_injective (f := code) ?_
    intro b c h
    have hcode := congrArg Fin.val h
    change ((b : ℤ) / 2 % 2).toNat = ((c : ℤ) / 2 % 2).toNat at hcode
    refine Subtype.ext (direct_iff_avoids.mp hB _ b.property _ c.property ?_)
    rw [differences_two]
    omega

/-- A positive difference of powers is at least the base gap times the larger base squared. -/
private theorem pow_gap {k m n : ℕ} (hk : 3 ≤ k) (hnm : n ≤ m) (hm : 1 ≤ m) :
    (m - n) * m^2 + n^k ≤ m^k := by
  cases k with
  | zero => omega
  | succ j =>
    have hj : 2 ≤ j := by omega
    calc
      (m - n) * m^2 + n^(j+1) ≤ (m - n) * m^j + n * m^j := by
        apply Nat.add_le_add
        · exact Nat.mul_le_mul_left _ (pow_le_pow_right' hm hj)
        · rw [pow_succ']
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnm j)
      _ = m^(j+1) := by rw [← Nat.add_mul, Nat.sub_add_cancel hnm, pow_succ']

private def differenceCode (k T : ℕ) (p : Bool × Fin (T^3) × Fin (T^2)) : ℤ :=
  let m := p.2.1.val
  let n := m - p.2.2.val
  let d := (m : ℤ)^k - (n : ℤ)^k
  if p.1 then d else -d

private theorem positive_difference_code {k T m n : ℕ} (hk : 3 ≤ k) (hT : 0 < T)
    (hnm : n ≤ m) (hsize : ((m : ℤ)^k - (n : ℤ)^k).natAbs < T^6) :
    ∃ p : Fin (T^3) × Fin (T^2),
      (p.1.val : ℤ)^k - ((p.1.val - p.2.val : ℕ) : ℤ)^k =
        (m : ℤ)^k - (n : ℤ)^k := by
  by_cases hmn : n = m
  · subst n
    exact ⟨(⟨0, by positivity⟩, ⟨0, by positivity⟩), by simp⟩
  have hg : 0 < m - n := by omega
  have hpow : n^k ≤ m^k := Nat.pow_le_pow_left hnm k
  have hint : ((m^k - n^k : ℕ) : ℤ) = (m : ℤ)^k - (n : ℤ)^k := by
    rw [Int.natCast_sub hpow, Int.natCast_pow, Int.natCast_pow]
  rw [← hint, Int.natAbs_natCast] at hsize
  have hgap : (m - n)*m^2 < T^6 := by
    have h := pow_gap hk hnm (by omega)
    omega
  have hm_square : m^2 < (T^3)^2 := by
    calc
      m^2 = 1*m^2 := by simp
      _ ≤ (m - n)*m^2 := Nat.mul_le_mul_right _ (by omega)
      _ < (T^3)^2 := by simpa only [← pow_mul] using hgap
  have hm : m < T^3 := by
    by_contra! h
    exact (not_le_of_gt hm_square) (Nat.pow_le_pow_left h 2)
  have hd : m - n < T^2 := by
    by_cases hs : m < T^2
    · omega
    · by_contra! h
      have hbound : (T^2)*(T^2)^2 ≤ (m-n)*m^2 :=
        Nat.mul_le_mul h (Nat.pow_le_pow_left (Nat.le_of_not_gt hs) 2)
      have heq : (T^2)*(T^2)^2 = T^6 := by ring
      omega
  have hrecover : m - (m - n) = n := by omega
  exact ⟨(⟨m, hm⟩, ⟨m - n, hd⟩), by simp only [hrecover]⟩

private theorem bounded_difference_code {k T : ℕ} (hk : 3 ≤ k) (hT : 0 < T) {x : ℤ}
    (hx : x ∈ differences (hooshmandPowerSet k)) (hsize : x.natAbs < T^6) :
    ∃ p : Bool × Fin (T^3) × Fin (T^2), differenceCode k T p = x := by
  obtain ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩ := hx
  rcases le_total n m with hnm | hmn
  · obtain ⟨p, hp⟩ := positive_difference_code hk hT hnm hsize
    exact ⟨(true, p), hp⟩
  · obtain ⟨p, hp⟩ := positive_difference_code hk hT hmn
      (by
        rw [← neg_sub ((m : ℤ)^k) ((n : ℤ)^k), Int.natAbs_neg]
        exact hsize)
    refine ⟨(false, p), ?_⟩
    change -((p.1.val : ℤ)^k - ((p.1.val - p.2.val : ℕ) : ℤ)^k) =
      (m : ℤ)^k - (n : ℤ)^k
    rw [hp, neg_sub]

/-- Finitely many translates cannot cover the integers by differences of kth powers. -/
private theorem not_finite_cover {k : ℕ} (hk : 3 ≤ k) {B : Set ℤ} (hB : B.Finite)
    (cover : ∀ x : ℤ, ∃ b ∈ B, x - b ∈ differences (hooshmandPowerSet k)) : False := by
  classical
  let := hB.fintype
  let N := Fintype.card B
  let T := 2*N + 3 + ∑ b : B, (b : ℤ).natAbs
  have hT : 0 < T := by dsimp [T]; omega
  have hTN : 2*N + 2 < T := by dsimp [T]; omega
  have hcenter (b : B) : (b : ℤ).natAbs < T := by
    have hsum : (b : ℤ).natAbs ≤ ∑ c : B, (c : ℤ).natAbs :=
      Finset.single_le_sum (f := fun c : B => (c : ℤ).natAbs)
        (fun c _ => Nat.zero_le (c : ℤ).natAbs) (Finset.mem_univ b)
    dsimp [T]
    omega
  let L := T^5 * (2*N + 1)
  have hroom : L + T < T^6 := by
    have hle : T ≤ T^5 := by simpa using
      (pow_le_pow_right' (show 1 ≤ T by omega) (show 1 ≤ 5 by decide))
    have hp : 0 < T^5 := by positivity
    calc
      L + T ≤ L + T^5 := Nat.add_le_add_left hle _
      _ = T^5 * (2*N + 2) := by dsimp [L]; ring
      _ < T^5 * T := Nat.mul_lt_mul_of_pos_left hTN hp
      _ = T^6 := by ring
  let decode (p : B × Bool × Fin (T^3) × Fin (T^2)) : ℤ :=
    (p.1 : ℤ) + differenceCode k T p.2
  have encodes (i : Fin L) : ∃ p, decode p = (i.val : ℤ) := by
    obtain ⟨b, hb, hd⟩ := cover (i.val : ℤ)
    have hsize : ((i.val : ℤ) - b).natAbs < T^6 := by
      have htriangle := Int.natAbs_sub_le (i.val : ℤ) b
      have hc : b.natAbs < T := hcenter ⟨b, hb⟩
      have hi := i.isLt
      simp only [Int.natAbs_natCast] at htriangle
      omega
    obtain ⟨p, hp⟩ := bounded_difference_code hk hT hd hsize
    refine ⟨(⟨b, hb⟩, p), ?_⟩
    change b + differenceCode k T p = _
    rw [hp]
    omega
  choose encode hencode using encodes
  have hinj : Function.Injective encode := by
    intro i j h
    apply Fin.ext
    exact_mod_cast ((hencode i).symm.trans ((congrArg decode h).trans (hencode j)))
  have hcount := Fintype.card_le_of_injective encode hinj
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at hcount
  change L ≤ N * (2 * (T^3 * T^2)) at hcount
  have hsmall : N * (2 * (T^3 * T^2)) < L := by
    calc
      N * (2 * (T^3 * T^2)) = T^5 * (2*N) := by ring
      _ < L := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  exact (not_le_of_gt hsmall) hcount

private theorem upper_aleph0 {k : ℕ} (hk : 3 ≤ k) :
    hooshmandUpperSubindex (hooshmandPowerSet k) = Cardinal.aleph0 := by
  apply le_antisymm (subfactor_card_le fun _ _ => Cardinal.mk_le_aleph0)
  have emptyDirect : hooshmandDirectAdd (hooshmandPowerSet k) ∅ := by
    intro p
    exact p.2.property.elim
  obtain ⟨B, _, hB⟩ := extend_subfactor emptyDirect
  have hInfinite : B.Infinite := Set.not_finite.mp fun hfin =>
    not_finite_cover hk hfin ((subfactor_iff_direct_cover (power_nonempty k)).mp hB).2
  have : Infinite B := Set.infinite_coe_iff.mpr hInfinite
  rw [← Cardinal.mk_eq_aleph0 B]
  exact card_le_upper_of_direct hB.1

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk
  by_cases h1 : k = 1
  · subst k
    simpa using upper_one
  by_cases h2 : k = 2
  · subst k
    simpa using upper_two
  rw [ite_eq_right h1, ite_eq_right h2]
  exact upper_aleph0 (by omega)
