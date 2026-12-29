"""Shared semantic domains. Each domain describes observable situations and client behavior without
saying which behaviors conform. Prompts show only this file's descriptions and the RFC text."""
from .common import LEAN

BOOL = "Bool"


def enum(*values):
    return list(values)


# name -> dict(split, sections, context, doc, fields=[(name, type, doc)])
# "sections" is the primary clause; "context" adds the cross-referenced sections.
DOMAINS = {
    "KeyShareOffer": dict(
        split="heldout", sections=["4.3.8"], context=["4.3.7", "9.2"], unbounded=True,
        doc="The key_share extension of an initial TLS 1.3 ClientHello that offers (EC)DHE. Groups are abstract "
            "numbers. The client sends both extensions with exactly these lists.",
        fields=[("supported", "List Nat", "named_group_list of the supported_groups extension, in wire order"),
                ("shares", "List Nat", "the group of each KeyShareEntry in client_shares, in wire order")]),
    "SignatureOffer": dict(
        split="heldout", sections=["4.3.3"], context=["4.5.2", "9.2"], unbounded=True,
        doc="The signature_algorithms extension that a TLS 1.3 client sends when it wants certificate "
            "authentication. The list holds the category of each SignatureScheme in wire order. Category 0: any scheme "
            "defined for TLS 1.3 handshake signatures. Category 1: an RSASSA-PKCS1-v1_5 scheme with SHA-2. Category 2: "
            "a legacy SHA-1 scheme. Category 3: a deprecated TLS 1.2 pair that RFC 9846 leaves unallocated, such as an "
            "MD5, SHA-224, or DSA pair.",
        fields=[("schemes", "List Nat", "category of each entry of supported_signature_algorithms, in wire order")]),
    "ClientCertificate": dict(
        split="heldout", sections=["4.5.1"], context=["4.4.2", "4.5.2", "4.5.1.2"],
        doc="The client's authentication flight after it accepted the server's Finished in a certificate-based "
            "handshake that runs to completion.",
        fields=[("requested", BOOL, "the server sent a CertificateRequest in this handshake"),
                ("suitable", BOOL, "the client has a suitable certificate available"),
                ("certificate", enum("omitted", "emptyList", "nonEmptyList"),
                 "the client's Certificate message: not sent, sent with an empty certificate_list, or sent with certificates"),
                ("sendsCertificateVerify", BOOL, "the client sends a CertificateVerify"),
                ("sendsFinished", BOOL, "the client sends a Finished")]),
    "CompatibilityMode": dict(
        split="dev", sections=["4.2.2"], context=["E.4", "5"],
        doc="The initial ClientHello's legacy_session_id and the dummy change_cipher_spec of a client that does "
            "not offer early data.",
        fields=[("compatMode", BOOL, "the client chose to operate in middlebox compatibility mode"),
                ("hasCachedOldSession", BOOL, "the client has a cached session ID set by a pre-TLS 1.3 server"),
                ("sessionId", enum("empty", "cachedValue", "fresh32", "otherNonEmpty"),
                 "legacy_session_id sent: zero length, the cached pre-TLS 1.3 session ID, a newly generated 32-byte value, or some other nonempty value"),
                ("sendsCcs", BOOL, "the client sends a dummy change_cipher_spec record immediately before its second flight")]),
    "RetryRequest": dict(
        split="heldout", sections=["4.2.4"], context=["4.2.3", "4.3.2", "4.3.8", "6.2"],
        doc="How a client that offered only TLS 1.3 reacts to a syntactically valid message whose Random marks it as a "
            "HelloRetryRequest. legacy_version is 0x0303, legacy_compression_method is 0, and there are no other extensions.",
        fields=[("version", enum("absent", "tls13", "other"), "the supported_versions extension: absent, selecting 0x0304, or selecting another value"),
                ("keyShare", enum("absent", "offeredWithoutShare", "alreadyShared", "notOffered"),
                 "the key_share extension: absent, or its selected_group was in supported_groups but had no share, already had a share in the ClientHello, or was not in supported_groups"),
                ("hasCookie", BOOL, "a well-formed cookie extension is present"),
                ("echoMatches", BOOL, "legacy_session_id_echo equals the ClientHello's legacy_session_id"),
                ("suiteOffered", BOOL, "cipher_suite was offered in the ClientHello"),
                ("secondRetry", BOOL, "the client already processed a HelloRetryRequest in this connection"),
                ("reaction", enum("sendsSecondHello", "abortIllegalParameter", "abortUnexpectedMessage",
                                  "abortMissingExtension", "abortOtherAlert", "abortNoAlert"),
                 "the client's reaction: it continues with an updated ClientHello, or it aborts with the named alert, some other alert, or no alert")]),
    "ServerHelloChecks": dict(
        split="heldout", sections=["4.2.3"], context=["4.3.1", "4.3.8", "6.2", "E.1"],
        doc="How a client that offered only TLS 1.3 and no pre_shared_key reacts to a syntactically valid ServerHello "
            "(not a HelloRetryRequest, none before it) with a key_share extension and without a downgrade marker in Random.",
        fields=[("version", enum("absent", "tls13", "other"), "the supported_versions extension: absent, selecting 0x0304, or selecting another value"),
                ("legacyVersion", enum("v0303", "v0304", "vOther"), "the legacy_version field"),
                ("echoMatches", BOOL, "legacy_session_id_echo equals the ClientHello's legacy_session_id"),
                ("suiteOffered", BOOL, "cipher_suite was offered in the ClientHello"),
                ("compressionZero", BOOL, "legacy_compression_method is 0"),
                ("groupShared", BOOL, "the group of server_share is a group for which the client sent a share"),
                ("reaction", enum("continues", "abortIllegalParameter", "abortProtocolVersion", "abortOtherAlert", "abortNoAlert"),
                 "the client's reaction: it continues the TLS 1.3 handshake, or it aborts with the named alert, some other alert, or no alert")]),
    "HelloAfterRetry": dict(
        split="heldout", sections=["4.2.4"], context=["4.3.8", "4.2.3", "6.2"],
        doc="How a client reacts to an otherwise valid TLS 1.3 ServerHello that follows a valid HelloRetryRequest and "
            "the client's second ClientHello.",
        fields=[("retryHadKeyShare", BOOL, "the HelloRetryRequest contained a key_share extension"),
                ("groupMatches", BOOL, "the group of server_share equals the HelloRetryRequest's selected_group; when that had no key_share: the group is one for which the client sent a share"),
                ("suiteMatches", BOOL, "cipher_suite equals the HelloRetryRequest's cipher_suite"),
                ("reaction", enum("continues", "abortIllegalParameter", "abortOtherAlert", "abortNoAlert"), "the client's reaction")]),
    "SecondClientHello": dict(
        split="heldout", sections=["4.2.2"], context=["4.3.2", "4.3.8", "4.2.4"],
        doc="The second ClientHello compared with the first, after a valid HelloRetryRequest. The first ClientHello "
            "offered no early_data and no pre_shared_key, and no other extension is involved.",
        fields=[("retryHasKeyShare", BOOL, "the HelloRetryRequest contained a key_share extension"),
                ("retryHasCookie", BOOL, "the HelloRetryRequest contained a cookie extension"),
                ("sameRandom", BOOL, "random is unchanged"),
                ("sameSessionId", BOOL, "legacy_session_id is unchanged"),
                ("sameSuites", BOOL, "cipher_suites is unchanged"),
                ("keyShare", enum("unchanged", "singleForSelected", "otherChange"),
                 "client_shares is unchanged, replaced by one new entry for the selected group, or changed in another way"),
                ("cookie", enum("absent", "copied", "altered"), "the cookie extension: not sent, sent with the received contents, or sent with other contents"),
                ("paddingChanged", BOOL, "a padding extension was added, removed, or resized")]),
    "SignatureCheck": dict(
        split="heldout", sections=["4.5.2"], context=["4.3.3", "6", "6.2"],
        doc="How a client reacts to a syntactically valid server CertificateVerify after it accepted the server's certificate chain.",
        fields=[("scheme", enum("modern", "pkcs1Sha2", "sha1Legacy"), "the algorithm field: a scheme defined for TLS 1.3 handshake signatures, an RSASSA-PKCS1-v1_5 scheme with SHA-2, or a legacy SHA-1 scheme"),
                ("offered", BOOL, "the client's signature_algorithms extension contained this scheme"),
                ("fitsKey", BOOL, "the scheme is compatible with the public key of the server's end-entity certificate"),
                ("verifies", BOOL, "the signature verifies under that key and scheme over the specified content"),
                ("reaction", enum("accepts", "abortDecryptError", "abortIllegalParameter", "abortOtherAlert", "abortNoAlert"), "the client's reaction")]),
    "KeyUpdateReceive": dict(
        split="dev", sections=["4.7.3"], context=["6", "6.2"],
        doc="How a client reacts to a KeyUpdate handshake message received after the server's Finished, complete in its record.",
        fields=[("bodyLength", enum("zero", "one", "two"), "number of bytes in the message body"),
                ("firstByte", enum("b0", "b1", "b2", "b255"), "value of the first body byte; meaningless when the body is empty"),
                ("reaction", enum("updatesNoResponse", "updatesOwesResponse", "abortIllegalParameter", "abortDecodeError", "abortOtherAlert", "abortNoAlert"),
                 "the client updates its receiving keys without or with recording that it owes a KeyUpdate, or it aborts with the named alert, some other alert, or no alert")]),
    "KeyUpdateSend": dict(
        split="heldout", sections=["4.7.3"], context=["5.5", "4.7"],
        doc="What a client with an established connection sends at a point where it may send. Key usage limits are far away.",
        fields=[("owesResponse", BOOL, "the client received a KeyUpdate with update_requested and has not sent a KeyUpdate since"),
                ("ownRequestPending", BOOL, "the client sent a KeyUpdate with update_requested and has not received a KeyUpdate since"),
                ("sends", enum("nothing", "keyUpdateNotRequested", "keyUpdateRequested"), "the KeyUpdate the client sends at this point"),
                ("thenApplicationData", BOOL, "directly afterwards the client sends an Application Data record")]),
    "AlertReceive": dict(
        split="heldout", sections=["6"], context=["6.1", "6.2"],
        doc="How a client reacts to a well-formed, protected alert record on an established TLS 1.3 connection.",
        fields=[("level", enum("warning", "fatal", "undefined"), "AlertLevel: 1, 2, or another value"),
                ("description", enum("closeNotify", "userCanceled", "listedError", "unknownCode"), "close_notify, user_canceled, an alert listed in Section 6.2, or an unassigned code"),
                ("reaction", enum("endOfData", "keepsReading", "errorClose"),
                 "the client treats it as orderly end of the server's data, ignores it and continues to read and deliver data, or closes the connection as failed")]),
    "ProtectedRecord": dict(
        split="heldout", sections=["5.4"], context=["5.1", "5.2", "6.2"], unbounded=True,
        doc="How a client reacts to a server record that deprotected successfully on an established connection. "
            "TLSCiphertext.length did not exceed its limit and no limit was reduced by an extension.",
        fields=[("contentLength", "Nat", "length of TLSInnerPlaintext.content"),
                ("paddingLength", "Nat", "number of zero bytes after the type"),
                ("type", enum("handshake", "alert", "applicationData", "changeCipherSpec", "undefined"), "the inner content type"),
                ("reaction", enum("accepts", "abortRecordOverflow", "abortUnexpectedMessage", "abortOtherAlert", "abortNoAlert"),
                 "the record layer passes the content on, or the client aborts with the named alert, some other alert, or no alert")]),
    "HelloExtensions": dict(
        split="dev", sections=["9.2"], context=["4.3", "4.3.9", "4.3.11"],
        doc="The extensions of an initial ClientHello by which a client attempts to negotiate TLS 1.3 using (EC)DHE and "
            "possibly also PSKs.",
        fields=[("supportedVersions", BOOL, "supported_versions with 0x0304 is present"),
                ("signatureAlgorithms", BOOL, "signature_algorithms is present"),
                ("supportedGroups", BOOL, "supported_groups is present"),
                ("keyShare", BOOL, "key_share is present, possibly with an empty list"),
                ("preSharedKey", BOOL, "pre_shared_key is present"),
                ("pskModes", BOOL, "psk_key_exchange_modes is present"),
                ("pskNotLast", BOOL, "pre_shared_key is present and some extension follows it"),
                ("duplicateType", BOOL, "two extensions in the block have the same type")]),
    "CcsReceive": dict(
        split="heldout", sections=["5"], context=["E.4", "6.2", "4.2.4"],
        doc="How a client that has sent its first ClientHello reacts to a change_cipher_spec record from the server.",
        fields=[("phase", enum("awaitingServerHello", "beforeServerFinished", "afterServerFinished"),
                 "no server handshake message has arrived; the ServerHello was accepted but the server's Finished has not arrived; or the server's Finished has been received"),
                ("isProtected", BOOL, "the record is encrypted and change_cipher_spec is its inner type"),
                ("singleByteOne", BOOL, "the payload is the single byte 0x01"),
                ("reaction", enum("drops", "abortUnexpectedMessage", "abortOtherAlert", "abortNoAlert"),
                 "the client drops the record and goes on, or aborts with the named alert, some other alert, or no alert")]),
}

# Bounded samples for the domains with infinite carriers.
SAMPLES = {
    "KeyShareOffer": "(lists 3 3).flatMap fun s => (lists 3 3).map fun k => ⟨s, k⟩",
    "SignatureOffer": "(lists 4 4).map fun s => ⟨s⟩",
    "ProtectedRecord": "[0, 1, 2, 100, 16383, 16384, 16385].flatMap fun c => [0, 1, 2, 100].flatMap fun p => "
                       "ProtectedRecord.Type_.all.flatMap fun t => ProtectedRecord.Reaction.all.map fun r => ⟨c, p, t, r⟩",
}


def type_name(field):
    # A trailing underscore avoids the Lean keyword `Type`.
    name = field[0].upper() + field[1:]
    return "Type_" if name == "Type" else name


def lean_type(field, kind):
    return type_name(field) if isinstance(kind, list) else kind


def lean_domain(name):
    d = DOMAINS[name]
    out = [f"/-! ## {name} -/", "", f"namespace {name}", ""]
    for field, kind, doc in d["fields"]:
        if isinstance(kind, list):
            t = type_name(field)
            out += [f"/-- {doc}. -/", f"inductive {t} where"] + [f"  | {v}" for v in kind] + [
                "  deriving DecidableEq, Repr", "",
                f"def {t}.all : List {t} := [{', '.join('.' + v for v in kind)}]",
                f"theorem {t}.complete (a : {t}) : a ∈ {t}.all := by cases a <;> decide", ""]
    out += [f"end {name}", "", f"/-- {d['doc']} -/", f"structure {name} where"]
    for field, kind, doc in d["fields"]:
        t = lean_type(field, kind)
        out += [f"  /-- {doc} -/", f"  «{field}» : {name + '.' + t if isinstance(kind, list) else t}"]
    out += ["  deriving DecidableEq, Repr", ""]
    if name in SAMPLES:
        out += [f"/-- A bounded sample. It does not cover the carrier. -/",
                f"def {name}.points : List {name} := {SAMPLES[name]}", ""]
        return "\n".join(out)
    body, close = "", ""
    names = []
    for field, kind, _ in d["fields"]:
        carrier = f"{name}.{type_name(field)}.all" if isinstance(kind, list) else "[false, true]"
        var = "x" + str(len(names))
        names.append(var)
        body += f"  {carrier}.flatMap fun {var} =>\n"
    out += [f"/-- Every value of the domain. -/", f"def {name}.points : List {name} :=", body + f"  [⟨{', '.join(names)}⟩]", ""]
    witness = ", ".join(
        f"{v}, " + (f"{name}.{type_name(f)}.complete {v}" if isinstance(k, list) else f"boolComplete {v}")
        for v, (f, k, _) in zip(names, d["fields"]))
    out += [f"theorem {name}.points_complete (x : {name}) : x ∈ {name}.points := by",
            f"  obtain ⟨{', '.join(names)}⟩ := x",
            f"  simp only [{name}.points, List.mem_flatMap, List.mem_singleton]",
            f"  exact ⟨{witness}, rfl⟩", ""]
    return "\n".join(out)


def emit():
    head = """module

/-!
Generated by refine/domains.py. Do not edit.
Shared semantic domains. No definition here says which behaviors conform to the RFC.
-/

@[expose] public section

theorem boolComplete (b : Bool) : b ∈ [false, true] := by cases b <;> decide

/-- Lists over `0..k-1` of length at most `n`. -/
def lists (k : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => [] :: (List.range k).flatMap fun a => (lists k n).map (a :: ·)

/-- A check over an enumeration that contains every value is a universal statement. -/
theorem forall_of_points {α : Type} {points : List α} (complete : ∀ x, x ∈ points) (p : α → Bool)
    (h : points.all p = true) (x : α) : p x = true :=
  List.all_eq_true.mp h x (complete x)

"""
    (LEAN / "Domains.lean").write_text(head + "\n".join(lean_domain(n) for n in DOMAINS), encoding="utf8")


if __name__ == "__main__":
    emit()
