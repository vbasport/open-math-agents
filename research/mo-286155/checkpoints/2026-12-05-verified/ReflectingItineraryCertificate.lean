import VerifiedReflectingExpandedHeight
import ObtuseReflectingEndpointNeighborhood

namespace OMA.S_mo_286155.ReflectingItineraryCertificate

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseDirectTipAim ObtuseReflectingFanCapReturn ReflectingBranchCertificate
open ObtuseReflectingEndpointNeighborhood

private theorem real_atTime (r : QRay) (t : ℚ) :
    point (r.atTime t)=advance r.real.origin r.real.direction (t:ℝ) := by
  apply Prod.ext <;> simp [point,QRay.atTime,QRay.real,advance]

private theorem coord_real (f : Face) (z : QPoint) :
    f.coordReal (point z)=(f.coord z:ℝ) := by
  cases f <;> rfl

private theorem signed_real (f : Face) (z : QPoint) :
    (f.signed z:ℝ)=f.signedReal (point z) := by
  cases f <;> simp [Face.signed,Face.signedReal,point,sideValue]

private theorem rate_real (f : Face) (v : QPoint) :
    (f.rate v:ℝ)=f.rateReal (point v) := by
  cases f <;> simp [Face.rate,Face.rateReal,point,sideValue]

theorem signed_advance (f : Face) (o v : Point) (t : ℝ) :
    f.signedReal (advance o v t)=f.signedReal o+t*f.rateReal v := by
  cases f <;> simp [Face.signedReal,Face.rateReal,sideValue,advance] <;> ring

theorem on_face {f : Face} {m : Mirror} {z : Point}
    (line : f.fits m) (member : z∈m.closedSegment) : f.signedReal z=0 := by
  cases f with
  | tilt k => exact side_at_closed_point line member
  | flat h => exact sub_eq_zero.mpr (level_at_closed_point line member)

theorem transverse_iff {f : Face} {m : Mirror} {v : Point} (line : f.fits m) :
    m.sideRate v≠0 ↔ f.rateReal v≠0 := by
  constructor
  · intro mRate zero
    apply mRate
    cases f with
    | tilt k =>
      have eq : m.tangent.1=(k:ℝ)*m.tangent.2 := by
        have support : side m (k:ℝ) 0 := line
        dsimp [Mirror.tangent]
        rw [support.1,support.2]
        ring
      have form : m.sideRate v=m.tangent.2*sideValue (k:ℝ) v := by
        dsimp only [Mirror.sideRate,sideValue]
        rw [eq]
        ring
      rw [form,show sideValue (k:ℝ) v=0 from zero,mul_zero]
    | flat h =>
      have support : base m (h:ℝ) := line
      have flat : m.tangent.2=0 := by simp [Mirror.tangent,support.1,support.2]
      dsimp only [Mirror.sideRate]
      rw [flat,show v.2=0 from zero]
      ring
  · intro rate
    cases f with
    | tilt k => exact transverse_to_tilt line rate
    | flat h => exact transverse_to_horizontal line rate

private theorem time_real (f : Face) (r : QRay) :
    (f.time r:ℝ)= -f.signedReal r.real.origin / f.rateReal r.real.direction := by
  simp only [Face.time,Rat.cast_div,Rat.cast_neg,signed_real,rate_real,QRay.real]

private theorem contact_time {f : Face} {m : Mirror} {r : QRay} {t : ℝ}
    (line : f.fits m) (hit : ClosedContact r.real m t) :
    f.rate r.direction≠0 ∧ t=(f.time r:ℝ) := by
  have rate := (transverse_iff line).mp hit.2.2
  have signed := on_face line hit.2.1
  rw [signed_advance] at signed
  constructor
  · intro zero
    apply rate
    change f.rateReal (point r.direction)=0
    rw [←rate_real,zero,Rat.cast_zero]
  · rw [time_real]
    exact (eq_div_iff rate).mpr (by linarith only [signed])

private theorem candidate_on_face {f : Face} {r : QRay} (rate : f.rate r.direction≠0) :
    f.signedReal (point (r.atTime (f.time r)))=0 := by
  rw [real_atTime,signed_advance,time_real]
  have nz : f.rateReal r.real.direction≠0 := by
    change f.rateReal (point r.direction)≠0
    rw [←rate_real]
    exact_mod_cast rate
  rw [div_mul_cancel₀ _ nz,add_neg_cancel]

private theorem real_bounce {f : Face} {m : Mirror} (line : f.fits m) (r : QRay) :
    (f.bounce r).real=afterHit r.real m (f.time r:ℝ) := by
  have reflectedEq : point (f.turn r.direction)=reflected m r.real.direction := by
    cases f with
    | tilt k =>
      have support : side m (k:ℝ) 0 := line
      rw [show reflected m r.real.direction=AcuteCapRates.turn (k:ℝ)
        (r.direction.1:ℝ) (r.direction.2:ℝ) from AcuteCapRates.reflection support _ _]
      apply Prod.ext <;> simp [Face.turn,point,AcuteCapRates.turn,AcuteCapRates.kick]
    | flat h =>
      rw [show reflected m r.real.direction=((r.direction.1:ℝ),-(r.direction.2:ℝ))
        from reflected_base line _ _]
      apply Prod.ext <;> simp [Face.turn,point]
  change (⟨point (r.atTime (f.time r)),point (f.turn r.direction)⟩ : Ray)=_
  rw [real_atTime,reflectedEq]
  rfl

private theorem bounds_contain_real (b : Bounds) (u : ℚ) :
    b.contains u=true ↔ b.containsReal (u:ℝ) := by
  obtain ⟨lo,hi⟩ := b
  cases lo <;> cases hi <;> simp [Bounds.contains,Bounds.containsReal,Option.all,Rat.cast_le]

private theorem can_hit_of_contact {c : ContactRange} {m : Mirror} {r : QRay} {t : ℝ}
    (fits : c.Fits m) (hit : ClosedContact r.real m t) :
    c.canHit r=true ∧ t=(c.face.time r:ℝ) := by
  obtain ⟨rate,time⟩ := contact_time fits.line hit
  have tPos : 0<c.face.time r := by
    have pos : 0<t := hit.1
    rw [time] at pos
    exact_mod_cast pos
  have member : point (r.atTime (c.face.time r))∈m.closedSegment := by
    rw [real_atTime,←time]
    exact hit.2.1
  have bounds := fits.limits _ member
  rw [coord_real] at bounds
  exact ⟨(Bool.and_eq_true _ _).mpr
    ⟨decide_eq_true ⟨rate,tPos⟩,(bounds_contain_real _ _).mpr bounds⟩,time⟩

private theorem contact_of_must_hit {c : ContactRange} {m : Mirror} {r : QRay}
    (fits : c.Fits m) (forced : c.mustHit r=true) :
    ClosedContact r.real m (c.face.time r:ℝ) := by
  obtain ⟨possible,range⟩ := (Bool.and_eq_true _ _).mp forced
  obtain ⟨rate,positive⟩ := of_decide_eq_true ((Bool.and_eq_true _ _).mp possible).1
  cases found : c.required with
  | none => simp [found,Option.any] at range
  | some interval =>
    obtain ⟨lo,hi⟩ := interval
    rw [found] at range
    have bounds : lo≤c.face.coord (r.atTime (c.face.time r)) ∧
        c.face.coord (r.atTime (c.face.time r))≤hi := of_decide_eq_true range
    let z := point (r.atTime (c.face.time r))
    have coord : c.face.coordReal z=(c.face.coord (r.atTime (c.face.time r)):ℝ) := coord_real _ _
    have member := fits.coverage found z (candidate_on_face rate)
      (by rw [coord]; exact_mod_cast bounds.1) (by rw [coord]; exact_mod_cast bounds.2)
    refine ⟨by exact_mod_cast positive,real_atTime r _ ▸ member,?_⟩
    apply (transverse_iff fits.line).mpr
    change c.face.rateReal (point r.direction)≠0
    rw [←rate_real]
    exact_mod_cast rate

/-- Check that the selected hit is required and that no possible
contact occurs earlier. -/
def checkFirst {n : ℕ} (config : Fin n → ContactRange) (r : QRay) (j : Fin n) : Bool :=
  (config j).mustHit r &&
    (List.finRange n).all fun i =>
      !(config i).canHit r || decide ((config j).face.time r≤(config i).face.time r)

/-- The rational scattering state after the prescribed sequence. -/
def itineraryEnd {n : ℕ} (config : Fin n → ContactRange) :
    List (Fin n) → QRay → QRay
  | [],r => r
  | j::tail,r => itineraryEnd config tail ((config j).face.bounce r)

/-- Check the physical first hit at every step of a specified
finite itinerary. -/
def checkItinerary {n : ℕ} (config : Fin n → ContactRange) :
    List (Fin n) → QRay → Bool
  | [],_ => true
  | j::tail,r => checkFirst config r j &&
      checkItinerary config tail ((config j).face.bounce r)

private theorem no_earlier_contact_of_check {n : ℕ} {m : Mirror}
    {config : Fin n → ContactRange} {r : QRay} {i j : Fin n} {t : ℝ}
    (head : checkFirst config r j=true) (fits : (config i).Fits m)
    (early : t<(config j).face.time r) (hit : ClosedContact r.real m t) : False := by
  have orders := ((Bool.and_eq_true _ _).mp head).2
  obtain ⟨possible,time⟩ := can_hit_of_contact fits hit
  have chosen := (List.all_eq_true.mp orders) i (List.mem_finRange i)
  have comparison : (config j).face.time r≤(config i).face.time r := by
    simpa [possible] using chosen
  rw [time] at early
  exact early.not_ge (by exact_mod_cast comparison)

private theorem first_of_check {n : ℕ} {ms : Fin n → Mirror}
    {config : Fin n → ContactRange} (fits : ∀ j, (config j).Fits (ms j))
    {r : QRay} {j : Fin n} (head : checkFirst config r j=true) :
    ClosedFirst ms r.real j ((config j).face.time r:ℝ) := by
  exact ⟨contact_of_must_hit (fits j) ((Bool.and_eq_true _ _).mp head).1,
    fun i _ early hit => no_earlier_contact_of_check head (fits i) early hit⟩

/-- A checked rational itinerary gives the exact sequence of actual
reflecting-tip first contacts and the final real ray state. -/
theorem follows_of_checkItinerary {n : ℕ} {ms : Fin n → Mirror}
    {config : Fin n → ContactRange} (fits : ∀ j, (config j).Fits (ms j))
    (word : List (Fin n)) (r : QRay) (checks : checkItinerary config word r=true) :
    ClosedFollows ms word r.real (itineraryEnd config word r).real := by
  induction word generalizing r with
  | nil => exact .nil _
  | cons j tail ih =>
    obtain ⟨head,rest⟩ := (Bool.and_eq_true _ _).mp checks
    have tailPath := ih ((config j).face.bounce r) rest
    rw [real_bounce (fits j).line] at tailPath
    exact .hit (first_of_check fits head) tailPath

/-- Check actual first contacts and require each to lie strictly inside
its prescribed coordinate range. -/
def checkInteriorItinerary {n : ℕ} (config : Fin n → ContactRange) :
    List (Fin n) → QRay → Bool
  | [],_ => true
  | j::tail,r =>
    let c := config j
    let u := c.face.coord (r.atTime (c.face.time r))
    (checkFirst config r j && c.required.any (fun (lo,hi) => decide (lo<u ∧ u<hi))) &&
      checkInteriorItinerary config tail (c.face.bounce r)

private theorem interior_of_range {c : ContactRange} {m : Mirror} {r : QRay}
    (bounds : ∀ {lo hi : ℚ}, c.required=some (lo,hi) →
      min (c.face.coordReal m.startPoint) (c.face.coordReal m.endPoint)≤(lo:ℝ) ∧
      (hi:ℝ)≤max (c.face.coordReal m.startPoint) (c.face.coordReal m.endPoint))
    (contact : ClosedContact r.real m (c.face.time r:ℝ))
    (strict : c.required.any (fun (lo,hi) =>
      decide (lo<c.face.coord (r.atTime (c.face.time r)) ∧ c.face.coord (r.atTime (c.face.time r))<hi))=true) :
    Hit r.real m (c.face.time r:ℝ) := by
  cases ends : c.required with
  | none => simp [ends,Option.any] at strict
  | some limits =>
    obtain ⟨lo,hi⟩ := limits
    rw [ends] at strict
    have within : lo<c.face.coord (r.atTime (c.face.time r)) ∧
        c.face.coord (r.atTime (c.face.time r))<hi := of_decide_eq_true strict
    have border := bounds ends
    have lower : (lo:ℝ)<c.face.coordReal (advance r.real.origin r.real.direction (c.face.time r:ℝ)) := by
      rw [←real_atTime,coord_real]
      exact_mod_cast within.1
    have upper : c.face.coordReal (advance r.real.origin r.real.direction (c.face.time r:ℝ))<(hi:ℝ) := by
      rw [←real_atTime,coord_real]
      exact_mod_cast within.2
    by_contra noHit
    rcases reaches_endpoint_if_skipped contact noHit with eq | eq
    all_goals
      rw [eq] at lower upper
      rcases le_total (c.face.coordReal m.startPoint) (c.face.coordReal m.endPoint) with order | order
      · rw [min_eq_left order,max_eq_right order] at border
        linarith only [lower,upper,border.1,border.2]
      · rw [min_eq_right order,max_eq_left order] at border
        linarith only [lower,upper,border.1,border.2]

/-- With strict coordinate bounds inside the physical endpoints, a
checked itinerary extends any prefix without adding endpoint hits. -/
theorem extend_of_checkInteriorItinerary {n : ℕ} {ms : Fin n → Mirror}
    {config : Fin n → ContactRange} (fits : ∀ j, (config j).Fits (ms j))
    (bounds : ∀ j {lo hi : ℚ}, (config j).required=some (lo,hi) →
      min ((config j).face.coordReal (ms j).startPoint)
        ((config j).face.coordReal (ms j).endPoint)≤(lo:ℝ) ∧
      (hi:ℝ)≤max ((config j).face.coordReal (ms j).startPoint)
        ((config j).face.coordReal (ms j).endPoint))
    (word : List (Fin n)) (r : QRay) (checks : checkInteriorItinerary config word r=true)
    {start : Ray} {prior : List (Fin n)} {count : ℕ}
    (past : CountedTipPrefix ms start prior r.real count) :
    CountedTipPrefix ms start (prior++word) (itineraryEnd config word r).real count := by
  induction word generalizing r prior with
  | nil => simpa [itineraryEnd] using past
  | cons j tail ih =>
    let c := config j
    obtain ⟨head,rest⟩ := (Bool.and_eq_true _ _).mp checks
    obtain ⟨required,strict⟩ := (Bool.and_eq_true _ _).mp head
    have first := first_of_check fits required
    have interior := interior_of_range (bounds j) first.1 strict
    have next : CountedTipPrefix ms start (prior++[j]) (c.face.bounce r).real count := by
      rw [real_bounce (fits j).line]
      exact .interior past first interior
    simpa [itineraryEnd,List.append_assoc] using ih (c.face.bounce r) rest next

/-- Check the height of the source and every reflection point in a
rational itinerary. Each intervening flight stays below the same limit. -/
def checkHeightCeiling {n : ℕ} (config : Fin n → ContactRange) (ceiling : ℚ) :
    List (Fin n) → QRay → Bool
  | [], r => decide (r.origin.2≤ceiling)
  | j::tail, r =>
    decide (r.origin.2≤ceiling) && checkHeightCeiling config ceiling tail ((config j).face.bounce r)

private theorem launch_height_of_check {n : ℕ} {config : Fin n → ContactRange}
    {ceiling : ℚ} {word : List (Fin n)} {r : QRay}
    (height : checkHeightCeiling config ceiling word r=true) : r.real.origin.2≤(ceiling:ℝ) := by
  change (r.origin.2:ℝ)≤(ceiling:ℝ)
  cases word with
  | nil => exact_mod_cast (of_decide_eq_true height : r.origin.2≤ceiling)
  | cons _ _ => exact_mod_cast (of_decide_eq_true ((Bool.and_eq_true _ _).mp height).1 : r.origin.2≤ceiling)

private theorem no_contact_before_height_bound {m : Mirror} {r : Ray} {s t H K : ℝ}
    (far : base m K) (higher : H<K) (initial : r.origin.2≤H)
    (terminal : (advance r.origin r.direction t).2≤H) (earlier : s<t)
    (contact : ClosedContact r m s) : False := by
  have level := level_at_closed_point far contact.2.1
  change r.origin.2+s*r.direction.2=K at level
  change r.origin.2+t*r.direction.2≤H at terminal
  rcases le_total 0 r.direction.2 with up | down
  · linarith only [level,terminal,higher,mul_le_mul_of_nonneg_right earlier.le up]
  · linarith only [level,initial,higher,mul_nonpos_of_nonneg_of_nonpos contact.1.le down]

/-- An upper mirror above all recorded flights cannot change a checked
interior itinerary. The rational ranges must fit the other mirrors. -/
theorem extend_of_checkInteriorItinerary_below {n : ℕ} {ms : Fin n → Mirror}
    {config : Fin n → ContactRange} {upper : Fin n} {ceiling : ℚ} {K : ℝ}
    (far : base (ms upper) K) (higher : (ceiling:ℝ)<K)
    (fits : ∀ j, j≠upper → (config j).Fits (ms j))
    (bounds : ∀ j, j≠upper → ∀ {lo hi : ℚ}, (config j).required=some (lo,hi) →
      min ((config j).face.coordReal (ms j).startPoint)
        ((config j).face.coordReal (ms j).endPoint)≤(lo:ℝ) ∧
      (hi:ℝ)≤max ((config j).face.coordReal (ms j).startPoint)
        ((config j).face.coordReal (ms j).endPoint))
    (word : List (Fin n)) (r : QRay) (avoids : upper∉word)
    (checks : checkInteriorItinerary config word r=true)
    (height : checkHeightCeiling config ceiling word r=true)
    {start : Ray} {prior : List (Fin n)} {count : ℕ}
    (past : CountedTipPrefix ms start prior r.real count) :
    CountedTipPrefix ms start (prior++word) (itineraryEnd config word r).real count := by
  induction word generalizing r prior with
  | nil => simpa [itineraryEnd] using past
  | cons j tail ih =>
    let c := config j
    have active : j≠upper := fun eq => avoids (eq ▸ List.mem_cons_self)
    obtain ⟨head,rest⟩ := (Bool.and_eq_true _ _).mp checks
    obtain ⟨earliest,strict⟩ := (Bool.and_eq_true _ _).mp head
    have required := ((Bool.and_eq_true _ _).mp earliest).1
    have lowTail := ((Bool.and_eq_true _ _).mp height).2
    have initial := launch_height_of_check height
    have terminal : (advance r.real.origin r.real.direction (c.face.time r:ℝ)).2≤(ceiling:ℝ) := by
      rw [←real_atTime]
      exact launch_height_of_check lowTail
    have first : ClosedFirst ms r.real j (c.face.time r:ℝ) := by
      refine ⟨contact_of_must_hit (fits j active) required,?_⟩
      intro i t early contact
      by_cases eq : i=upper
      · subst i
        exact no_contact_before_height_bound far higher initial terminal early contact
      · exact no_earlier_contact_of_check earliest (fits i eq) early contact
    have interior := interior_of_range (bounds j active) first.1 strict
    have next : CountedTipPrefix ms start (prior++[j]) (c.face.bounce r).real count := by
      rw [real_bounce (fits j active).line]
      exact .interior past first interior
    simpa [itineraryEnd,List.append_assoc] using ih (c.face.bounce r)
      (fun present => avoids (List.mem_cons_of_mem _ present)) rest lowTail next

/-- A failed rational contact test excludes a transverse physical contact. -/
theorem no_contact_at_of_check {c : ContactRange} {m : Mirror} (fits : c.Fits m)
    {r : QRay} (clear : c.canHit r=false) (t : ℝ) : ¬ClosedContact r.real m t := by
  intro hit
  have possible := (can_hit_of_contact fits hit).1
  simp [clear] at possible

/-- A terminal state with no possible rational contact has no physical
transverse contact, including at endpoints. -/
theorem no_contact_of_check {n : ℕ} {ms : Fin n → Mirror}
    {config : Fin n → ContactRange} (fits : ∀ j, (config j).Fits (ms j))
    (r : QRay) (clear : (List.finRange n).all (fun j => !(config j).canHit r)=true) :
    ∀ j t, ¬ClosedContact r.real (ms j) t := by
  intro j t
  apply no_contact_at_of_check (fits j) _ t
  simpa using (List.all_eq_true.mp clear) j (List.mem_finRange j)

#print axioms follows_of_checkItinerary
#print axioms extend_of_checkInteriorItinerary
#print axioms extend_of_checkInteriorItinerary_below
#print axioms no_contact_at_of_check
#print axioms no_contact_of_check

end OMA.S_mo_286155.ReflectingItineraryCertificate
