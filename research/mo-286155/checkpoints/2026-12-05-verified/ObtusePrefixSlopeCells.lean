import ObtuseUnfoldedWindows

namespace OMA.S_mo_286155.ObtusePrefixSlopeCells

open MirrorTipConventions MirrorEndpointEvents MirrorWordUnfold
open MirrorSlopeSigns MirrorSlopePaths MirrorSlopeCells RaySegmentTest
open ObtuseReflectingEndpointNeighborhood

/-- The signed displacement of an endpoint from a directed ray. -/
noncomputable def rayDeterminant (r : Ray) (endpoint : Point) : ℝ :=
  r.direction.1*(endpoint.2-r.origin.2)-r.direction.2*(endpoint.1-r.origin.1)

noncomputable def rayDenominator (r : Ray) (m : Mirror) : ℝ :=
  rayDeterminant r m.endPoint-rayDeterminant r m.startPoint

noncomputable def rayHitTime (r : Ray) (m : Mirror) : ℝ :=
  numerator r.origin m/rayDenominator r m

private theorem ray_denominator_is_rate (r : Ray) (m : Mirror) :
    rayDenominator r m=m.sideRate r.direction := by
  dsimp [rayDenominator,rayDeterminant,Mirror.sideRate,Mirror.tangent]
  ring

private theorem ray_intersection {r : Ray} {m : Mirror} {t parameter : ℝ}
    (transverse : rayDenominator r m≠0) :
    advance r.origin r.direction t=advance m.startPoint m.tangent parameter ↔
      t*rayDenominator r m=numerator r.origin m ∧
        parameter*rayDenominator r m= -rayDeterminant r m.startPoint := by
  let aim := advance r.origin r.direction 1
  have direction : toward r.origin aim=r.direction := by
    apply Prod.ext <;> dsimp [aim,toward,advance] <;> ring
  have value (p : Point) : orient r.origin aim p=rayDeterminant r p := by
    dsimp [aim,orient,advance,rayDeterminant]
    ring
  have test := intersection_iff r.origin aim m t parameter
  rw [direction,value,value] at test
  exact test transverse

private theorem bounds_of_product {parameter : ℝ} (bounds : 0≤parameter*(1-parameter)) : 0≤parameter ∧ parameter≤1 := by
  rcases mul_nonneg_iff.mp bounds with ⟨low,high⟩ | ⟨low,high⟩
  · exact ⟨low,sub_nonneg.mp high⟩
  · linarith only [low,high]

/-- Exact signed tests for a transverse contact for any directed ray. Endpoints use weak inequalities. -/
theorem closed_contact_determinants {r : Ray} {m : Mirror} {t : ℝ} :
    ClosedContact r m t ↔
      rayDenominator r m≠0 ∧ t=rayHitTime r m ∧ 0<t ∧ rayDeterminant r m.startPoint*rayDeterminant r m.endPoint≤0 := by
  let D := rayDenominator r m
  have product (parameter : ℝ) (location : parameter*D= -rayDeterminant r m.startPoint) :
      rayDeterminant r m.startPoint*rayDeterminant r m.endPoint= -(parameter*(1-parameter))*(D*D) := by
    have leftEq : rayDeterminant r m.startPoint= -parameter*D := by linarith only [location]
    have rightEq : rayDeterminant r m.endPoint=(1-parameter)*D := by
      have value : D=rayDeterminant r m.endPoint-rayDeterminant r m.startPoint := rfl
      linarith only [location,value]
    rw [leftEq,rightEq]
    ring
  constructor
  · rintro ⟨positive,⟨parameter,low,high,point⟩,cross⟩
    have transverse : D≠0 := by simpa only [D,ray_denominator_is_rate] using cross
    obtain ⟨elapsed,coordinate⟩ := (ray_intersection transverse).mp point
    refine ⟨transverse,(eq_div_iff transverse).mpr elapsed,positive,?_⟩
    rw [product parameter coordinate]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg low (sub_nonneg.mpr high)))
      (mul_self_nonneg D)
  · rintro ⟨transverse,rfl,positive,inside⟩
    let parameter := -rayDeterminant r m.startPoint/D
    have coordinate : parameter*D= -rayDeterminant r m.startPoint := div_mul_cancel₀ _ transverse
    rw [product parameter coordinate] at inside
    have positiveDenominator := mul_self_pos.mpr transverse
    have stays : 0≤parameter*(1-parameter) :=
      neg_nonpos.mp (nonpos_of_mul_nonpos_left inside positiveDenominator)
    obtain ⟨low,high⟩ := bounds_of_product stays
    refine ⟨positive,⟨parameter,low,high,(ray_intersection transverse).mpr ?_⟩,?_⟩
    · exact ⟨div_mul_cancel₀ _ transverse,coordinate⟩
    · rwa [←ray_denominator_is_rate]

/-- Exact signed tests for a transverse contact in the positive
horizontal launch chart. Endpoints use weak inequalities. -/
theorem closed_chart_test {o : Point} {m : Mirror} {u t : ℝ} :
    ClosedContact ⟨o,(1,u)⟩ m t ↔
      denominator o m u≠0 ∧ t=time o m u ∧ 0<t ∧ left o m u*right o m u≤0 := by
  have leftEq : rayDeterminant ⟨o,(1,u)⟩ m.startPoint=left o m u := by
    simp [rayDeterminant,left]
  have rightEq : rayDeterminant ⟨o,(1,u)⟩ m.endPoint=right o m u := by
    simp [rayDeterminant,right]
  simpa only [rayDenominator,rayHitTime,leftEq,rightEq,denominator,time] using
    (closed_contact_determinants (r := ⟨o,(1,u)⟩) (m := m) (t := t))

private theorem closed_has_iff {n : ℕ} {o : Point} {M : Fin n → Mirror} {u v : ℝ}
    (same : SameData o M u v) (j : Fin n) :
    ClosedContact ⟨o,(1,u)⟩ (M j) (time o (M j) u) ↔
      ClosedContact ⟨o,(1,v)⟩ (M j) (time o (M j) v) := by
  obtain ⟨leftSign,rightSign,denomSign⟩ := same.1 j
  have covering := (sign_mul leftSign rightSign).2
  have positive : 0<time o (M j) u ↔ 0<time o (M j) v := by
    unfold SameSign at denomSign
    simp only [time,div_pos_iff,denomSign.1,denomSign.2]
  simp only [closed_chart_test,true_and]
  exact and_congr (nz_sign denomSign) (and_congr positive (by simpa only [not_lt] using not_congr covering))

/-- The contacts that exist in an unfolded scene, and the order
of their times. Order data is needed only for mirrors actually hit
by the same unfolded ray. -/
structure SameContacts {n : ℕ} (o : Point) (M : Fin n → Mirror) (u v : ℝ) : Prop where
  present : ∀ j, ClosedContact ⟨o,(1,u)⟩ (M j) (time o (M j) u) ↔
    ClosedContact ⟨o,(1,v)⟩ (M j) (time o (M j) v)
  before : ∀ i j, ClosedContact ⟨o,(1,u)⟩ (M i) (time o (M i) u) →
    ClosedContact ⟨o,(1,u)⟩ (M j) (time o (M j) u) →
    (time o (M i) u<time o (M j) u ↔ time o (M i) v<time o (M j) v)

theorem SameContacts.symm {n : ℕ} {o : Point} {M : Fin n → Mirror} {u v : ℝ}
    (same : SameContacts o M u v) : SameContacts o M v u :=
  ⟨fun j => (same.present j).symm,fun i j hitI hitJ =>
    (same.before i j ((same.present i).mpr hitI) ((same.present j).mpr hitJ)).symm⟩

private theorem same_contacts_of_same_data {n : ℕ} {o : Point} {M : Fin n → Mirror} {u v : ℝ}
    (data : SameData o M u v) : SameContacts o M u v :=
  ⟨closed_has_iff data,fun i j hitI hitJ =>
    order_iff data i j (closed_chart_test.mp hitI).1 (closed_chart_test.mp hitJ).1⟩

private def Eligible {n : ℕ} (o : Point) (M : Fin n → Mirror) (u T : ℝ) (j : Fin n) : Prop :=
  ClosedContact ⟨o,(1,u)⟩ (M j) (time o (M j) u) ∧ T<time o (M j) u

private theorem eligible_at_checkpoint {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {o : Point} {u T : ℝ} {a : Ray} (state : ClosedCheckpoint ms word o 1 u a T) (j : Fin n) :
    Eligible o (copy ms word) u T j ↔ ∃ t, ClosedContact a (ms j) t := by
  constructor
  · rintro ⟨contact,after⟩
    let t := time o (copy ms word j) u-T
    refine ⟨t,(closed_chart_contact state (sub_pos.mpr after) j).mpr ?_⟩
    rw [show T+t=time o (copy ms word j) u by dsimp [t]; ring]
    exact contact
  · rintro ⟨t,contact⟩
    have absolute := (closed_chart_contact state contact.1 j).mp contact
    have eq := (closed_chart_test.mp absolute).2.1
    exact ⟨eq ▸ absolute,eq ▸ lt_add_of_pos_right T contact.1⟩

private theorem first_at_checkpoint {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {o : Point} {u T : ℝ} {a : Ray} (state : ClosedCheckpoint ms word o 1 u a T) (i : Fin n) :
    (∃ t, ClosedFirst ms a i t) ↔ Eligible o (copy ms word) u T i ∧
      ∀ j, Eligible o (copy ms word) u T j → time o (copy ms word i) u≤time o (copy ms word j) u := by
  constructor
  · rintro ⟨t,hit,first⟩
    refine ⟨(eligible_at_checkpoint state i).mpr ⟨t,hit⟩,fun j eligible => ?_⟩
    obtain ⟨s,competitor⟩ := (eligible_at_checkpoint state j).mp eligible
    have own := (closed_chart_test.mp ((closed_chart_contact state hit.1 i).mp hit)).2.1
    have other := (closed_chart_test.mp ((closed_chart_contact state competitor.1 j).mp competitor)).2.1
    rw [←own,←other]
    by_contra! earlier
    exact first j s (by linarith only [earlier]) competitor
  · rintro ⟨eligible,nearest⟩
    obtain ⟨t,hit⟩ := (eligible_at_checkpoint state i).mp eligible
    refine ⟨t,hit,fun j s earlier competitor => ?_⟩
    have own := (closed_chart_test.mp ((closed_chart_contact state hit.1 i).mp hit)).2.1
    have other := (closed_chart_test.mp ((closed_chart_contact state competitor.1 j).mp competitor)).2.1
    have claimed := nearest j ((eligible_at_checkpoint state j).mpr ⟨s,competitor⟩)
    linarith only [own,other,earlier,claimed]

private theorem eligibility_transfers {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {o : Point} {u v U V : ℝ} {a b : Ray} (stateU : ClosedCheckpoint ms word o 1 u a U)
    (stateV : ClosedCheckpoint ms word o 1 v b V) (data : SameContacts o (copy ms word) u v) (j : Fin n) :
    Eligible o (copy ms word) u U j ↔ Eligible o (copy ms word) v V j := by
  have transfer (x y : ℝ) (p q : Ray) (U V : ℝ)
      (P : ClosedCheckpoint ms word o 1 x p U) (Q : ClosedCheckpoint ms word o 1 y q V)
      (data : SameContacts o (copy ms word) x y) :
      Eligible o (copy ms word) x U j → Eligible o (copy ms word) y V j := by
    intro candidate
    have contact := (data.present j).mp candidate.1
    refine ⟨contact,?_⟩
    rcases word.eq_nil_or_concat with empty | ⟨prior,i,wordEq⟩
    · rw [Q.empty_time empty]
      exact contact.1
    · have last : some i=word.getLast? := by rw [wordEq,List.concat_eq_append]; simp
      have priorHit := P.previous_hit i last
      have atU := (closed_chart_test.mp priorHit).2.1
      have atV := (closed_chart_test.mp (Q.previous_hit i last)).2.1
      rw [atV]
      have after := candidate.2
      rw [atU] at after
      exact (data.before i j (atU ▸ priorHit) candidate.1).mp after
  exact ⟨transfer u v a b U V stateU stateV data,transfer v u b a V U stateV stateU data.symm⟩

/-- Two launches that reach a common prefix can compare their next
physical outcomes using only the sign data of that unfolded scene.
The comparison includes singleton cells whose launch hits a tip. -/
theorem closed_next_step_same_contacts {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {o : Point} {u v : ℝ} {a b : Ray}
    (firstPath : ClosedFollows ms word ⟨o,(1,u)⟩ a)
    (secondPath : ClosedFollows ms word ⟨o,(1,v)⟩ b)
    (data : SameContacts o (copy ms word) u v) :
    (∀ j, (∃ t, ClosedFirst ms a j t) ↔ (∃ t, ClosedFirst ms b j t)) ∧
    ((∀ j t, ¬ClosedContact a (ms j) t) ↔ (∀ j t, ¬ClosedContact b (ms j) t)) := by
  have transfer (x y : ℝ) (p q : Ray) (U V : ℝ)
      (P : ClosedCheckpoint ms word o 1 x p U) (Q : ClosedCheckpoint ms word o 1 y q V)
      (data : SameContacts o (copy ms word) x y) (i : Fin n)
      (first : ∃ t, ClosedFirst ms p i t) : ∃ t, ClosedFirst ms q i t := by
    obtain ⟨available,nearest⟩ := (first_at_checkpoint P i).mp first
    have eligibility := eligibility_transfers P Q data
    refine (first_at_checkpoint Q i).mpr ⟨(eligibility i).mp available,fun j candidate => ?_⟩
    have rival := (eligibility j).mpr candidate
    have compare := data.before j i rival.1 available.1
    exact le_of_not_gt (fun earlier => (not_lt_of_ge (nearest j rival)) (compare.mpr earlier))
  obtain ⟨U,P⟩ := exists_closed_checkpoint firstPath
  obtain ⟨V,Q⟩ := exists_closed_checkpoint secondPath
  have eligible := eligibility_transfers P Q data
  refine ⟨fun j => ⟨transfer u v a b U V P Q data j,transfer v u b a V U Q P data.symm j⟩,?_⟩
  constructor
  · intro clear j t candidate
    have other := (eligible j).mpr ((eligible_at_checkpoint Q j).mpr ⟨t,candidate⟩)
    obtain ⟨τ,hit⟩ := (eligible_at_checkpoint P j).mp other
    exact clear j τ hit
  · intro clear j t candidate
    have other := (eligible j).mp ((eligible_at_checkpoint P j).mpr ⟨t,candidate⟩)
    obtain ⟨τ,hit⟩ := (eligible_at_checkpoint Q j).mp other
    exact clear j τ hit

/-- Full affine sign data is sufficient for comparing the next
physical step of two rays with a common prefix. -/
theorem closed_next_step_same_data {n : ℕ} {ms : Fin n → Mirror} {word : List (Fin n)}
    {o : Point} {u v : ℝ} {a b : Ray}
    (firstPath : ClosedFollows ms word ⟨o,(1,u)⟩ a)
    (secondPath : ClosedFollows ms word ⟨o,(1,v)⟩ b)
    (data : SameData o (copy ms word) u v) :
    (∀ j, (∃ t, ClosedFirst ms a j t) ↔ (∃ t, ClosedFirst ms b j t)) ∧
    ((∀ j t, ¬ClosedContact a (ms j) t) ↔ (∀ j t, ¬ClosedContact b (ms j) t)) :=
  closed_next_step_same_contacts firstPath secondPath (same_contacts_of_same_data data)

private theorem empty_copy {n : ℕ} (ms : Fin n → Mirror) : copy ms []=ms := by
  funext j
  unfold copy
  cases ms j
  simp [MirrorFrame.Frame.mirror,frame_point,wordPoint]

/-- The affine sign cuts for the one unfolded scene after a prefix.
Their number depends only on the mirror count, even for a long word. -/
noncomputable def nextCuts {n : ℕ} (ms : Fin n → Mirror) (o : Point) (word : List (Fin n)) :
    List ℝ :=
  critical o (copy ms word) 0

theorem next_data_of_no_cut {n : ℕ} {ms : Fin n → Mirror} {o : Point} {word : List (Fin n)}
    {u v : ℝ} (ordered : u≤v) (empty : ∀ x∈nextCuts ms o word, x<u ∨ v<x) :
    SameData o (copy ms word) u v := by
  have data := data_between ordered empty [] (by simp)
  rw [empty_copy] at data
  exact data

/-- A sample and every other slope in the same cell of a reachable
prefix have the same next mirror options and the same clearance. -/
theorem same_next_on_prefix_cell {n : ℕ} {ms : Fin n → Mirror} {o : Point} {word : List (Fin n)}
    {lo hi u v : ℝ} {a b : Ray}
    (uIn : u∈Set.Icc lo hi) (vIn : v∈Set.Icc lo hi)
    (empty : ∀ x∈nextCuts ms o word, x<lo ∨ hi<x)
    (firstPath : ClosedFollows ms word ⟨o,(1,u)⟩ a)
    (secondPath : ClosedFollows ms word ⟨o,(1,v)⟩ b) :
    (∀ j, (∃ t, ClosedFirst ms a j t) ↔ (∃ t, ClosedFirst ms b j t)) ∧
    ((∀ j t, ¬ClosedContact a (ms j) t) ↔ (∀ j t, ¬ClosedContact b (ms j) t)) := by
  apply closed_next_step_same_data firstPath secondPath
  rcases le_total u v with ordered | ordered
  · exact next_data_of_no_cut ordered (fun x member =>
      (empty x member).imp (·.trans_le uIn.1) (vIn.2.trans_lt ·))
  · exact (next_data_of_no_cut ordered (fun x member =>
      (empty x member).imp (·.trans_le vIn.1) (uIn.2.trans_lt ·))).symm

/-- A finite certificate may split a slope region, continue a
common prefix, or certify a clear exit from that prefix. Each
continuation and exit uses one checked sample with the same sign
data as all slopes in its region. -/
inductive SlopeCertificate {n : ℕ} (ms : Fin n → Mirror) (o : Point) :
    List (Fin n) → Set ℝ → Prop
  | split {word : List (Fin n)} {region : Set ℝ} (pieces : List (Set ℝ))
      (covers : ∀ u∈region, ∃ piece∈pieces, u∈piece)
      (certifies : ∀ piece∈pieces, SlopeCertificate ms o word piece) :
      SlopeCertificate ms o word region
  | stepOfContacts {word : List (Fin n)} {region : Set ℝ} {i : Fin n} {sample t : ℝ} {a : Ray}
      (prefixPath : ClosedFollows ms word ⟨o,(1,sample)⟩ a)
      (first : ClosedFirst ms a i t)
      (uniform : ∀ u∈region, SameContacts o (copy ms word) sample u)
      (tail : SlopeCertificate ms o (word++[i]) region) :
      SlopeCertificate ms o word region
  | clearOfContacts {word : List (Fin n)} {region : Set ℝ} {sample : ℝ} {a : Ray}
      (prefixPath : ClosedFollows ms word ⟨o,(1,sample)⟩ a)
      (exit : ∀ j t, ¬ClosedContact a (ms j) t)
      (uniform : ∀ u∈region, SameContacts o (copy ms word) sample u) :
      SlopeCertificate ms o word region

/-- A sample with complete sign data supplies a continuation
in the adaptive certificate. -/
theorem SlopeCertificate.step {n : ℕ} {ms : Fin n → Mirror} {o : Point}
    {word : List (Fin n)} {region : Set ℝ} {i : Fin n} {sample t : ℝ} {a : Ray}
    (path : ClosedFollows ms word ⟨o,(1,sample)⟩ a)
    (first : ClosedFirst ms a i t)
    (uniform : ∀ u∈region, SameData o (copy ms word) sample u)
    (tail : SlopeCertificate ms o (word++[i]) region) : SlopeCertificate ms o word region :=
  .stepOfContacts path first (fun u inside => same_contacts_of_same_data (uniform u inside)) tail

/-- A sample with complete sign data supplies a clear exit in
the adaptive certificate. -/
theorem SlopeCertificate.clear {n : ℕ} {ms : Fin n → Mirror} {o : Point}
    {word : List (Fin n)} {region : Set ℝ} {sample : ℝ} {a : Ray}
    (path : ClosedFollows ms word ⟨o,(1,sample)⟩ a)
    (exit : ∀ j t, ¬ClosedContact a (ms j) t)
    (uniform : ∀ u∈region, SameData o (copy ms word) sample u) : SlopeCertificate ms o word region :=
  .clearOfContacts path exit (fun u inside => same_contacts_of_same_data (uniform u inside))

/-- A checked adaptive certificate proves escape for every slope
in its region that arrives along the stated common prefix. -/
theorem SlopeCertificate.sound {n : ℕ} {ms : Fin n → Mirror} {o : Point}
    {word : List (Fin n)} {region : Set ℝ} (cert : SlopeCertificate ms o word region)
    {u : ℝ} (inside : u∈region) (path : ∃ a, ClosedFollows ms word ⟨o,(1,u)⟩ a) :
    EscapesWithReflectingTips ms ⟨o,(1,u)⟩ := by
  induction cert with
  | split pieces covers certifies ih =>
    obtain ⟨piece,member,located⟩ := covers u inside
    exact ih piece member located path
  | stepOfContacts samplePath first uniform tail ih =>
    obtain ⟨a,reaches⟩ := path
    obtain ⟨t,next⟩ := (closed_next_step_same_contacts samplePath reaches (uniform u inside)).1 _
      |>.mp ⟨_,first⟩
    exact ih inside ⟨_,append_first reaches next⟩
  | clearOfContacts samplePath exit uniform =>
    obtain ⟨a,reaches⟩ := path
    refine ⟨_,a,reaches,?_,(closed_next_step_same_contacts samplePath reaches (uniform u inside)).2.mp exit⟩
    intro zero
    have direction := (closed_unfolded reaches).1
    rw [zero] at direction
    have first := congrArg Prod.fst direction
    simp [Orthogonal.apply] at first

/-- A finite certificate from the empty word certifies the
entire launch region under reflecting tips. -/
theorem escape_of_slope_certificate {n : ℕ} {ms : Fin n → Mirror} {o : Point} {region : Set ℝ}
    (cert : SlopeCertificate ms o [] region) {u : ℝ} (inside : u∈region) :
    EscapesWithReflectingTips ms ⟨o,(1,u)⟩ :=
  cert.sound inside ⟨_,.nil _⟩

#print axioms next_data_of_no_cut
#print axioms same_next_on_prefix_cell
#print axioms SlopeCertificate.sound
#print axioms escape_of_slope_certificate
#print axioms closed_next_step_same_contacts
#print axioms closed_next_step_same_data
#print axioms closed_contact_determinants
#print axioms closed_chart_test

end OMA.S_mo_286155.ObtusePrefixSlopeCells
