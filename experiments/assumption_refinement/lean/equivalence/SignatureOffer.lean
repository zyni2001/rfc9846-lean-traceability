import Domains
set_option maxHeartbeats 400000
theorem exists_of_index {D : Type} (p : D → Bool) (l : List D) (k : Nat)
    (h : (l[k]?.map p) = some true) : ∃ x, p x = true := by
  cases e : l[k]? with
  | none => simp [e] at h
  | some a => exact ⟨a, by simpa [e] using h⟩
namespace C0
def schemeCountOk (l : List Nat) : Bool :=
  decide (1 ≤ l.length) && decide (l.length ≤ 32767)

/-- `seen` records whether a category-2 (SHA-1) entry has already appeared.
    Returns false if a non-legacy entry follows one. -/
def legacyLast : Bool → List Nat → Bool
  | _, [] => true
  | seen, x :: xs =>
    if x == 2 then legacyLast true xs
    else (!seen) && legacyLast false xs

def S (x : SignatureOffer) : Bool :=
  let l := x.schemes
  schemeCountOk l && !(l.contains 3) && legacyLast false l
end C0
namespace C1
/-- Material implication on Bool: `a → b`. -/
def imp (a b : Bool) : Bool := !a || b

/-- Holds when every category-2 (legacy) entry is followed only by category-2 entries,
    i.e. legacy values are listed as the lowest priority. -/
def legacyLast : List Nat → Bool
  | [] => true
  | 2 :: rest => rest.all (fun c => c == 2)
  | _ :: rest => legacyLast rest

/-- Situation: the client sends `signature_algorithms` (true for every value in this domain). -/
def sendsSigAlgs (_x : SignatureOffer) : Bool := true

/-- Situation: some entry is a deprecated TLS 1.2 pair (category 3). -/
def hasDeprecated (x : SignatureOffer) : Bool := x.schemes.contains 3

/-- Situation: some entry is a legacy SHA-1 value (category 2). -/
def hasLegacy (x : SignatureOffer) : Bool := x.schemes.contains 2

def S (x : SignatureOffer) : Bool :=
  -- 1. Deprecated pairs MUST NOT be offered: deprecated present → false.
  imp (hasDeprecated x) false &&
  -- 2. Legacy values MUST be listed last: legacy present → all later entries legacy.
  imp (hasLegacy x) (legacyLast x.schemes) &&
  -- 3. Syntax bound: 2..2^16-2 bytes, i.e. 1..32767 two-byte entries.
  imp (sendsSigAlgs x)
    (decide (1 ≤ x.schemes.length) && decide (x.schemes.length ≤ 32767))
end C1
namespace C2
def sigEntriesCountOk (xs : List Nat) : Bool :=
  decide (1 ≤ xs.length) && decide (xs.length ≤ 32767)

def sigNoDeprecatedPairs (xs : List Nat) : Bool :=
  xs.all (fun c => c != 3)

def sigLegacyIsSuffix : List Nat → Bool
  | [] => true
  | c :: cs => if c == 2 then cs.all (fun d => d == 2) else sigLegacyIsSuffix cs

def S (x : SignatureOffer) : Bool :=
  sigEntriesCountOk x.«schemes» &&
  sigNoDeprecatedPairs x.«schemes» &&
  sigLegacyIsSuffix x.«schemes»
end C2
namespace C3
/-- Once a category-2 (legacy SHA-1) entry appears, every later entry must also be category 2. -/
def legacyLast : List Nat → Bool
  | [] => true
  | c :: cs => if c == 2 then cs.all (fun d => d == 2) else legacyLast cs

def S (x : SignatureOffer) : Bool :=
  decide (1 ≤ x.schemes.length) &&
  decide (x.schemes.length ≤ 32767) &&
  !(x.schemes.any (fun c => c == 3)) &&
  legacyLast x.schemes
end C3
namespace C4
/-- Scans the category list. `seen` records whether a category-2 (legacy SHA-1) entry
has already occurred. After that point every entry must also be category 2. -/
def legacyLast (seen : Bool) : List Nat → Bool
  | [] => true
  | c :: cs => if seen then (c == 2) && legacyLast true cs else legacyLast (c == 2) cs

/-- Client conformance of the signature_algorithms offer under RFC 9846 Sections 4.3.3
and 4.5.2 and the list bound in the SignatureSchemeList syntax. -/
def S (x : SignatureOffer) : Bool :=
  -- SignatureSchemeList syntax bound: 2 ≤ 2n ≤ 2^16 - 2 octets, two octets per entry
  Nat.ble 2 (2 * x.schemes.length) && Nat.ble (2 * x.schemes.length) 65534 &&
  -- category 3 (MD5, SHA-224, DSA pairs) MUST NOT be offered
  x.schemes.all (fun c => c != 3) &&
  -- category 2 (legacy SHA-1) MUST be listed after all other algorithms
  legacyLast false x.schemes
end C4
namespace C5
/-- Walks the list in wire order. `seen` records whether a category-2 entry
    has already appeared; any later non-2 entry violates the rule that
    legacy SHA-1 schemes are listed after all other algorithms. -/
def legacyLast : Bool → List Nat → Bool
  | _, [] => true
  | seen, c :: cs =>
    if c == 2 then legacyLast true cs
    else (!seen) && legacyLast seen cs

def S (x : SignatureOffer) : Bool :=
  let xs := x.schemes
  decide (1 ≤ xs.length) &&
  decide (xs.length ≤ 32767) &&
  !xs.contains 3 &&
  legacyLast false xs
end C5
namespace C6
def sigAfterLegacyOk : List Nat → Bool
  | [] => true
  | c :: cs => if c == 2 then cs.all (fun d => d == 2) else sigAfterLegacyOk cs

def sigNoDeprecated (xs : List Nat) : Bool :=
  !xs.any (fun c => c == 3)

def S (x : SignatureOffer) : Bool :=
  decide (2 ≤ 2 * x.schemes.length) &&
  decide (2 * x.schemes.length ≤ 2 ^ 16 - 2) &&
  sigNoDeprecated x.schemes &&
  sigAfterLegacyOk x.schemes
end C6
namespace C7
/-- Category 3 pairs (MD5, SHA-224, DSA) MUST NOT be offered. -/
def noDeprecated (l : List Nat) : Bool :=
  l.all (fun c => c != 3)

/-- Every SHA-1 (category 2) entry must come after all other entries,
    i.e. once a category-2 entry occurs, only category-2 entries follow. -/
def legacyLast : List Nat → Bool
  | [] => true
  | c :: rest =>
    if c == 2 then rest.all (fun d => d == 2)
    else legacyLast rest

/-- The list must hold between 1 and 2^15 - 1 = 32767 entries
    (`<2..2^16-2>` bytes, two bytes per SignatureScheme). -/
def lengthOk (l : List Nat) : Bool :=
  decide (1 ≤ l.length ∧ l.length ≤ 32767)

def S (x : SignatureOffer) : Bool :=
  lengthOk x.schemes && noDeprecated x.schemes && legacyLast x.schemes
end C7
namespace C8
/-- Category 0 (TLS 1.3 handshake schemes), 1 (RSASSA-PKCS1-v1_5 SHA-2, MAY appear) and
    2 (legacy SHA-1, MAY appear only as lowest priority) are the only categories that can
    appear without breaking a MUST. Category 3 is forbidden outright. -/
def allowedCategory (c : Nat) : Bool :=
  c == 0 || c == 1 || c == 2

/-- Legacy (category 2) entries must be the lowest priority: once a 2 appears,
    every later entry must also be 2. -/
def legacyIsSuffix : List Nat → Bool
  | [] => true
  | 2 :: cs => cs.all (fun c => c == 2)
  | _ :: cs => legacyIsSuffix cs

/-- SignatureSchemeList<2..2^16-2>: 2 to 65534 bytes, i.e. 1 to 32767 two-byte schemes. -/
def lengthInBounds (cs : List Nat) : Bool :=
  decide (1 ≤ cs.length) && decide (cs.length ≤ 32767)

def S (x : SignatureOffer) : Bool :=
  let cs := x.schemes
  lengthInBounds cs &&
  cs.all allowedCategory &&
  !(cs.contains 3) &&
  legacyIsSuffix cs
end C8
theorem e_0_1 : ∀ x : SignatureOffer, C0.S x = C1.S x := fun x => by first | rfl | (simp only [C0.schemeCountOk, C0.legacyLast, C0.S, C1.imp, C1.legacyLast, C1.sendsSigAlgs, C1.hasDeprecated, C1.hasLegacy, C1.S]; done) | (simp only [C0.schemeCountOk, C0.legacyLast, C0.S, C1.imp, C1.legacyLast, C1.sendsSigAlgs, C1.hasDeprecated, C1.hasLegacy, C1.S]; grind) | (simp [C0.schemeCountOk, C0.legacyLast, C0.S, C1.imp, C1.legacyLast, C1.sendsSigAlgs, C1.hasDeprecated, C1.hasLegacy, C1.S]; done) | (cases x; simp [C0.schemeCountOk, C0.legacyLast, C0.S, C1.imp, C1.legacyLast, C1.sendsSigAlgs, C1.hasDeprecated, C1.hasLegacy, C1.S]; grind)
theorem e_0_2 : ∀ x : SignatureOffer, C0.S x = C2.S x := fun x => by first | rfl | (simp only [C0.schemeCountOk, C0.legacyLast, C0.S, C2.sigEntriesCountOk, C2.sigNoDeprecatedPairs, C2.sigLegacyIsSuffix, C2.S]; done) | (simp only [C0.schemeCountOk, C0.legacyLast, C0.S, C2.sigEntriesCountOk, C2.sigNoDeprecatedPairs, C2.sigLegacyIsSuffix, C2.S]; grind) | (simp [C0.schemeCountOk, C0.legacyLast, C0.S, C2.sigEntriesCountOk, C2.sigNoDeprecatedPairs, C2.sigLegacyIsSuffix, C2.S]; done) | (cases x; simp [C0.schemeCountOk, C0.legacyLast, C0.S, C2.sigEntriesCountOk, C2.sigNoDeprecatedPairs, C2.sigLegacyIsSuffix, C2.S]; grind)
theorem e_0_3 : ∀ x : SignatureOffer, C0.S x = C3.S x := fun x => by first | rfl | (simp only [C0.schemeCountOk, C0.legacyLast, C0.S, C3.legacyLast, C3.S]; done) | (simp only [C0.schemeCountOk, C0.legacyLast, C0.S, C3.legacyLast, C3.S]; grind) | (simp [C0.schemeCountOk, C0.legacyLast, C0.S, C3.legacyLast, C3.S]; done) | (cases x; simp [C0.schemeCountOk, C0.legacyLast, C0.S, C3.legacyLast, C3.S]; grind)
theorem e_0_4 : ∀ x : SignatureOffer, C0.S x = C4.S x := fun x => by first | rfl | (simp only [C0.schemeCountOk, C0.legacyLast, C0.S, C4.legacyLast, C4.S]; done) | (simp only [C0.schemeCountOk, C0.legacyLast, C0.S, C4.legacyLast, C4.S]; grind) | (simp [C0.schemeCountOk, C0.legacyLast, C0.S, C4.legacyLast, C4.S]; done) | (cases x; simp [C0.schemeCountOk, C0.legacyLast, C0.S, C4.legacyLast, C4.S]; grind)
theorem e_0_5 : ∀ x : SignatureOffer, C0.S x = C5.S x := fun x => by first | rfl | (simp only [C0.schemeCountOk, C0.legacyLast, C0.S, C5.legacyLast, C5.S]; done) | (simp only [C0.schemeCountOk, C0.legacyLast, C0.S, C5.legacyLast, C5.S]; grind) | (simp [C0.schemeCountOk, C0.legacyLast, C0.S, C5.legacyLast, C5.S]; done) | (cases x; simp [C0.schemeCountOk, C0.legacyLast, C0.S, C5.legacyLast, C5.S]; grind)
theorem e_0_6 : ∀ x : SignatureOffer, C0.S x = C6.S x := fun x => by first | rfl | (simp only [C0.schemeCountOk, C0.legacyLast, C0.S, C6.sigAfterLegacyOk, C6.sigNoDeprecated, C6.S]; done) | (simp only [C0.schemeCountOk, C0.legacyLast, C0.S, C6.sigAfterLegacyOk, C6.sigNoDeprecated, C6.S]; grind) | (simp [C0.schemeCountOk, C0.legacyLast, C0.S, C6.sigAfterLegacyOk, C6.sigNoDeprecated, C6.S]; done) | (cases x; simp [C0.schemeCountOk, C0.legacyLast, C0.S, C6.sigAfterLegacyOk, C6.sigNoDeprecated, C6.S]; grind)
theorem e_0_7 : ∀ x : SignatureOffer, C0.S x = C7.S x := fun x => by first | rfl | (simp only [C0.schemeCountOk, C0.legacyLast, C0.S, C7.noDeprecated, C7.legacyLast, C7.lengthOk, C7.S]; done) | (simp only [C0.schemeCountOk, C0.legacyLast, C0.S, C7.noDeprecated, C7.legacyLast, C7.lengthOk, C7.S]; grind) | (simp [C0.schemeCountOk, C0.legacyLast, C0.S, C7.noDeprecated, C7.legacyLast, C7.lengthOk, C7.S]; done) | (cases x; simp [C0.schemeCountOk, C0.legacyLast, C0.S, C7.noDeprecated, C7.legacyLast, C7.lengthOk, C7.S]; grind)
theorem e_0_8 : ∀ x : SignatureOffer, C0.S x = C8.S x := fun x => by first | rfl | (simp only [C0.schemeCountOk, C0.legacyLast, C0.S, C8.allowedCategory, C8.legacyIsSuffix, C8.lengthInBounds, C8.S]; done) | (simp only [C0.schemeCountOk, C0.legacyLast, C0.S, C8.allowedCategory, C8.legacyIsSuffix, C8.lengthInBounds, C8.S]; grind) | (simp [C0.schemeCountOk, C0.legacyLast, C0.S, C8.allowedCategory, C8.legacyIsSuffix, C8.lengthInBounds, C8.S]; done) | (cases x; simp [C0.schemeCountOk, C0.legacyLast, C0.S, C8.allowedCategory, C8.legacyIsSuffix, C8.lengthInBounds, C8.S]; grind)
