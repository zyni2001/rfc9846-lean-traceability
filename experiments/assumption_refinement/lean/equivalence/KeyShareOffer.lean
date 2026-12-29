import Domains
set_option maxHeartbeats 400000
theorem exists_of_index {D : Type} (p : D → Bool) (l : List D) (k : Nat)
    (h : (l[k]?.map p) = some true) : ∃ x, p x = true := by
  cases e : l[k]? with
  | none => simp [e] at h
  | some a => exact ⟨a, by simpa [e] using h⟩
namespace C0
def noDupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && noDupNat xs

def isSubseqNat : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
      if x == y then isSubseqNat xs ys else isSubseqNat (x :: xs) ys

def S (x : KeyShareOffer) : Bool :=
  decide (1 ≤ x.supported.length) &&
  decide (x.supported.length ≤ 32767) &&
  decide (x.shares.length * 5 ≤ 65535) &&
  x.supported.all (fun g => decide (g < 65536)) &&
  x.shares.all (fun g => decide (g < 65536)) &&
  noDupNat x.supported &&
  noDupNat x.shares &&
  isSubseqNat x.shares x.supported
end C0
namespace C1
def imp (p q : Bool) : Bool := !p || q

/-- no element occurs twice in the list -/
def allDistinct : List Nat → Bool
  | [] => true
  | a :: as => !(as.contains a) && allDistinct as

/-- `xs` is a non-contiguous subsequence of `ys` (same relative order) -/
def isSubseq : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then isSubseq as bs else isSubseq (a :: as) bs

def S (x : KeyShareOffer) : Bool :=
  let sup := x.supported
  let shr := x.shares
  -- 1. Syntax: named_group_list<2..2^16-1> (bytes) => 1..32767 groups
  imp true (decide (1 ≤ sup.length ∧ sup.length ≤ 32767)) &&
  -- 2. Syntax: client_shares<0..2^16-1>; each KeyShareEntry >= 5 bytes => at most 13107 entries
  imp true (decide (shr.length * 5 ≤ 65535)) &&
  -- 3. Syntax: NamedGroup is a uint16
  sup.all (fun g => imp true (decide (g < 65536))) &&
  shr.all (fun g => imp true (decide (g < 65536))) &&
  -- 4. supported_groups MUST NOT contain duplicate entries
  imp true (allDistinct sup) &&
  -- 5. Clients MUST NOT offer multiple KeyShareEntry values for the same group
  imp true (allDistinct shr) &&
  -- 6. Clients MUST NOT offer shares for groups not in supported_groups
  shr.all (fun g => imp (shr.contains g) (sup.contains g)) &&
  -- 7. Shares MUST correspond to supported groups in the same order (non-contiguous subset)
  imp true (isSubseq shr sup)
end C1
namespace C2
def noDupNat : List Nat → Bool
  | [] => true
  | a :: rest => !(rest.contains a) && noDupNat rest

def isSubseq : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then isSubseq as bs else isSubseq (a :: as) bs

def S (x : KeyShareOffer) : Bool :=
  let sup := x.«supported»
  let shr := x.«shares»
  decide (1 ≤ sup.length) &&
  decide (sup.length ≤ 32767) &&
  decide (shr.length ≤ 13107) &&
  sup.all (fun g => decide (g < 65536)) &&
  shr.all (fun g => decide (g < 65536)) &&
  noDupNat sup &&
  noDupNat shr &&
  shr.all (fun g => sup.contains g) &&
  isSubseq shr sup
end C2
namespace C3
def noDupNat : List Nat → Bool
  | [] => true
  | a :: as => !(as.contains a) && noDupNat as

def isSubseqNat : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a == b then isSubseqNat as bs else isSubseqNat (a :: as) bs

def S (x : KeyShareOffer) : Bool :=
  -- named_group_list<2..2^16-1>: byte length, 2 bytes per NamedGroup
  decide (1 ≤ x.supported.length) &&
  decide (2 * x.supported.length ≤ 65535) &&
  -- client_shares<0..2^16-1>: each KeyShareEntry is at least 5 bytes
  decide (5 * x.shares.length ≤ 65535) &&
  -- NamedGroup is a 16-bit value
  x.supported.all (fun g => decide (g < 65536)) &&
  x.shares.all (fun g => decide (g < 65536)) &&
  -- supported_groups MUST NOT contain duplicates
  noDupNat x.supported &&
  -- MUST NOT offer multiple shares for the same group
  noDupNat x.shares &&
  -- MUST NOT offer shares for groups not in supported_groups
  x.shares.all (fun g => x.supported.contains g) &&
  -- MUST appear in the same order as supported_groups (subsequence)
  isSubseqNat x.shares x.supported
end C3
namespace C4
def noDup : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && noDup xs

/-- `xs` is a subsequence of `ys` (order preserved, gaps allowed). -/
def isSubseq : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x == y then isSubseq xs ys else isSubseq (x :: xs) ys

def S (x : KeyShareOffer) : Bool :=
  -- named_group_list<2..2^16-1>: 2 bytes per group, so 1..32767 groups
  (decide (1 ≤ x.«supported».length) && decide (x.«supported».length ≤ 32767)) &&
  -- client_shares<0..2^16-1>: each KeyShareEntry is at least 5 bytes, so at most 13107 entries
  decide (x.«shares».length ≤ 13107) &&
  -- NamedGroup is a 16-bit value
  x.«supported».all (fun g => decide (g < 65536)) &&
  x.«shares».all (fun g => decide (g < 65536)) &&
  -- supported_groups MUST NOT contain duplicate entries
  noDup x.«supported» &&
  -- each share MUST correspond to a supported group, in the same order (empty list allowed)
  isSubseq x.«shares» x.«supported» &&
  -- MUST NOT offer multiple KeyShareEntry values for the same group
  noDup x.«shares»
end C4
namespace C5
/-- Every group code fits in a uint16 `NamedGroup`. -/
def allU16 (xs : List Nat) : Bool :=
  xs.all (fun g => decide (g < 65536))

/-- No element occurs more than once. -/
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs

/-- `ys` is an order-preserving, not necessarily contiguous subsequence of `xs`
    (`ys` is a subsequence of `xs`). -/
def isSubseqB : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then isSubseqB as bs else isSubseqB (a :: as) bs

/-- Encoding bounds of the key_share extension and supported_groups extension
    in the initial ClientHello, plus the MUST / MUST NOT rules of RFC 9846
    §4.3.7, §4.3.8 and §9.2 that constrain what a client offers. -/
def S (x : KeyShareOffer) : Bool :=
  let s := x.supported
  let k := x.shares
  -- named_group_list<2..2^16-1>: 2 to 65535 bytes, i.e. 1 to 32767 groups
  decide (1 ≤ s.length) && decide (s.length ≤ 32767) &&
  -- each KeyShareEntry is >= 5 bytes (group + length + >=1 byte), client_shares<0..2^16-1>
  decide (5 * k.length ≤ 65535) &&
  -- NamedGroup is a uint16
  allU16 s && allU16 k &&
  -- supported_groups MUST NOT contain duplicates; no group may have two shares
  nodupB s && nodupB k &&
  -- each share corresponds to a supported group, in the same order (may be a subset, may omit preferred groups)
  isSubseqB k s
end C5
namespace C6
/-- `isSubseq sh sup` holds iff `sh` is a (not necessarily contiguous) subsequence of `sup`,
    i.e. every share's group occurs in `sup` and the shares appear in the same order. -/
def isSubseq : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then isSubseq as bs else isSubseq (a :: as) bs

/-- No two entries of the list are equal. -/
def noDup : List Nat → Bool
  | [] => true
  | a :: as => !(as.contains a) && noDup as

/-- Every element fits in the 16-bit NamedGroup code point space (bound `n`). -/
def allBelow (n : Nat) (l : List Nat) : Bool :=
  l.all (fun g => decide (g < n))

def S (x : KeyShareOffer) : Bool :=
  let sup := x.«supported»
  let sh := x.«shares»
  -- supported_groups: named_group_list<2..2^16-1> bytes, i.e. 1..32767 two-byte NamedGroups
  decide (1 ≤ sup.length) && decide (sup.length ≤ 32767) && allBelow 65536 sup &&
  -- supported_groups MUST NOT contain duplicates
  noDup sup &&
  -- client_shares<0..2^16-1> bytes; each KeyShareEntry is at least 5 bytes
  decide (sh.length * 5 ≤ 65535) && allBelow 65536 sh &&
  -- MUST NOT offer multiple KeyShareEntry values for the same group
  noDup sh &&
  -- every share's group is supported, and shares appear in supported_groups order
  isSubseq sh sup
end C6
namespace C7
/-- `xs` is a (not necessarily contiguous) subsequence of `ys`, order preserved. -/
def ksIsSubseq : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then ksIsSubseq as bs else ksIsSubseq (a :: as) bs

/-- No duplicate entries. -/
def ksNoDup : List Nat → Bool
  | [] => true
  | a :: l => !(l.contains a) && ksNoDup l

/-- A client's key_share offer conforms to the mandatory rules of RFC 9846 §4.3.7, §4.3.8, §9.2. -/
def S (x : KeyShareOffer) : Bool :=
  -- named_group_list MUST NOT contain duplicates
  ksNoDup x.supported &&
  -- clients MUST NOT offer multiple KeyShareEntry values for the same group
  ksNoDup x.shares &&
  -- each share corresponds to a supported group, in the same order (non-contiguous subset allowed)
  ksIsSubseq x.shares x.supported &&
  -- NamedGroupList<2..2^16-1>: at least one 2-byte group, at most 2^16-1 bytes
  decide (1 ≤ x.supported.length) &&
  decide (2 * x.supported.length ≤ 65535) &&
  -- KeyShareClientHello.client_shares<0..2^16-1>: each KeyShareEntry is at least 5 bytes
  decide (5 * x.shares.length ≤ 65535) &&
  -- NamedGroup is a 16-bit code point
  x.supported.all (fun g => decide (g ≤ 65535)) &&
  x.shares.all (fun g => decide (g ≤ 65535))
end C7
namespace C8
-- `isSubseq xs ys`: xs occurs in ys preserving order (not necessarily contiguous).
def isSubseq : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then isSubseq as bs else isSubseq (a :: as) bs

-- `hasDup xs`: some element of xs occurs at least twice.
def hasDup : List Nat → Bool
  | [] => false
  | a :: as => as.contains a || hasDup as

def S (x : KeyShareOffer) : Bool :=
  let sup := x.supported
  let shr := x.shares
  -- §4.3.7 syntax: named_group_list<2..2^16-1>, i.e. 1..32767 groups
  decide (1 ≤ sup.length) && decide (2 * sup.length ≤ 65535) &&
  -- §4.3.7: no duplicate entries in named_group_list
  !hasDup sup &&
  -- §4.3.8 syntax: client_shares<0..2^16-1>; each entry >= 5 bytes
  decide (5 * shr.length ≤ 65535) &&
  -- §4.3.8: no two KeyShareEntry values for the same group
  !hasDup shr &&
  -- §4.3.8: every share's group is listed in supported_groups
  shr.all (fun g => sup.contains g) &&
  -- §4.3.8: same relative order; subset may be non-contiguous
  isSubseq shr sup
end C8
theorem e_0_1 : ∀ x : KeyShareOffer, C0.S x = C1.S x := fun x => by first | rfl | (simp only [C0.noDupNat, C0.isSubseqNat, C0.S, C1.imp, C1.allDistinct, C1.isSubseq, C1.S]; done) | (simp only [C0.noDupNat, C0.isSubseqNat, C0.S, C1.imp, C1.allDistinct, C1.isSubseq, C1.S]; grind) | (simp [C0.noDupNat, C0.isSubseqNat, C0.S, C1.imp, C1.allDistinct, C1.isSubseq, C1.S]; done) | (cases x; simp [C0.noDupNat, C0.isSubseqNat, C0.S, C1.imp, C1.allDistinct, C1.isSubseq, C1.S]; grind)
theorem e_0_2 : ∀ x : KeyShareOffer, C0.S x = C2.S x := fun x => by first | rfl | (simp only [C0.noDupNat, C0.isSubseqNat, C0.S, C2.noDupNat, C2.isSubseq, C2.S]; done) | (simp only [C0.noDupNat, C0.isSubseqNat, C0.S, C2.noDupNat, C2.isSubseq, C2.S]; grind) | (simp [C0.noDupNat, C0.isSubseqNat, C0.S, C2.noDupNat, C2.isSubseq, C2.S]; done) | (cases x; simp [C0.noDupNat, C0.isSubseqNat, C0.S, C2.noDupNat, C2.isSubseq, C2.S]; grind)
theorem e_0_3 : ∀ x : KeyShareOffer, C0.S x = C3.S x := fun x => by first | rfl | (simp only [C0.noDupNat, C0.isSubseqNat, C0.S, C3.noDupNat, C3.isSubseqNat, C3.S]; done) | (simp only [C0.noDupNat, C0.isSubseqNat, C0.S, C3.noDupNat, C3.isSubseqNat, C3.S]; grind) | (simp [C0.noDupNat, C0.isSubseqNat, C0.S, C3.noDupNat, C3.isSubseqNat, C3.S]; done) | (cases x; simp [C0.noDupNat, C0.isSubseqNat, C0.S, C3.noDupNat, C3.isSubseqNat, C3.S]; grind)
theorem e_0_4 : ∀ x : KeyShareOffer, C0.S x = C4.S x := fun x => by first | rfl | (simp only [C0.noDupNat, C0.isSubseqNat, C0.S, C4.noDup, C4.isSubseq, C4.S]; done) | (simp only [C0.noDupNat, C0.isSubseqNat, C0.S, C4.noDup, C4.isSubseq, C4.S]; grind) | (simp [C0.noDupNat, C0.isSubseqNat, C0.S, C4.noDup, C4.isSubseq, C4.S]; done) | (cases x; simp [C0.noDupNat, C0.isSubseqNat, C0.S, C4.noDup, C4.isSubseq, C4.S]; grind)
theorem e_0_5 : ∀ x : KeyShareOffer, C0.S x = C5.S x := fun x => by first | rfl | (simp only [C0.noDupNat, C0.isSubseqNat, C0.S, C5.allU16, C5.nodupB, C5.isSubseqB, C5.S]; done) | (simp only [C0.noDupNat, C0.isSubseqNat, C0.S, C5.allU16, C5.nodupB, C5.isSubseqB, C5.S]; grind) | (simp [C0.noDupNat, C0.isSubseqNat, C0.S, C5.allU16, C5.nodupB, C5.isSubseqB, C5.S]; done) | (cases x; simp [C0.noDupNat, C0.isSubseqNat, C0.S, C5.allU16, C5.nodupB, C5.isSubseqB, C5.S]; grind)
theorem e_0_6 : ∀ x : KeyShareOffer, C0.S x = C6.S x := fun x => by first | rfl | (simp only [C0.noDupNat, C0.isSubseqNat, C0.S, C6.isSubseq, C6.noDup, C6.allBelow, C6.S]; done) | (simp only [C0.noDupNat, C0.isSubseqNat, C0.S, C6.isSubseq, C6.noDup, C6.allBelow, C6.S]; grind) | (simp [C0.noDupNat, C0.isSubseqNat, C0.S, C6.isSubseq, C6.noDup, C6.allBelow, C6.S]; done) | (cases x; simp [C0.noDupNat, C0.isSubseqNat, C0.S, C6.isSubseq, C6.noDup, C6.allBelow, C6.S]; grind)
theorem e_0_7 : ∀ x : KeyShareOffer, C0.S x = C7.S x := fun x => by first | rfl | (simp only [C0.noDupNat, C0.isSubseqNat, C0.S, C7.ksIsSubseq, C7.ksNoDup, C7.S]; done) | (simp only [C0.noDupNat, C0.isSubseqNat, C0.S, C7.ksIsSubseq, C7.ksNoDup, C7.S]; grind) | (simp [C0.noDupNat, C0.isSubseqNat, C0.S, C7.ksIsSubseq, C7.ksNoDup, C7.S]; done) | (cases x; simp [C0.noDupNat, C0.isSubseqNat, C0.S, C7.ksIsSubseq, C7.ksNoDup, C7.S]; grind)
theorem e_0_8 : ∀ x : KeyShareOffer, C0.S x = C8.S x := fun x => by first | rfl | (simp only [C0.noDupNat, C0.isSubseqNat, C0.S, C8.isSubseq, C8.hasDup, C8.S]; done) | (simp only [C0.noDupNat, C0.isSubseqNat, C0.S, C8.isSubseq, C8.hasDup, C8.S]; grind) | (simp [C0.noDupNat, C0.isSubseqNat, C0.S, C8.isSubseq, C8.hasDup, C8.S]; done) | (cases x; simp [C0.noDupNat, C0.isSubseqNat, C0.S, C8.isSubseq, C8.hasDup, C8.S]; grind)
