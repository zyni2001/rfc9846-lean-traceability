# RFC 9846 and the scope of the Lean client

This review compares the behavior and configuration of the pinned client across 27 source files. Here, "unmarked" means that neither of the two standard comment patterns identifies the choice relative to the RFC in the modules we checked. The authors may have documented it elsewhere.

The [BWRC follow-up](FOLLOWUP.md) adds cases H and I, refines B and C, and records the Lean check of the local declarations used in A.

## A. The configuration type excludes an empty initial list

[RFC §4.3.8](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.3.8) and [§9.2](https://www.rfc-editor.org/rfc/rfc9846.html#section-9.2) allow a client to send a key_share extension with an empty list so the server can select a group. Requiring the extension and requiring a nonempty list are separate conditions.

[Config.lean 46–48](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Config.lean#L46-L48) requires keyShareGroups to be both nonempty and an order-preserving subsequence. [buildClientHello](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/ClientHello.lean#L115-L121) constructs the initial offer from that list. A successful initial offer cannot start from an empty configured list. The empty list is a subsequence of every list, so the order condition alone does not establish nonemptiness. The comment describes the presence of shares but leaves the difference in scope implicit. This finding concerns only the initial configuration. It says nothing about retries or other OpenSSL configurations.

Document the general rule and this client's initial policy separately. Profile.lean contains the two local statements checked in the follow-up. From a built upstream checkout, run `lake env lean /absolute/path/to/Profile.lean`. These statements cannot establish the interpretation of the text, the entire sending path, or the existence of a valid configuration.

## B. The certificate request branch assumes no suitable client credentials

[§4.5.1](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.5.1) makes the empty certificate list conditional. The [configuration fields](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Config.lean#L34-L56) provide no client credential selector. When a request reaches the sending step, [Client.lean 52–61](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Client.lean#L52-L61) uses [emptyCertificate](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/Authentication.lean#L202-L206). Without a request, the client omits the message. This models a client that supplies no credentials. It does not establish that every client must return an empty list.

This scope restriction emerges across several definitions. The constructor names the empty response, but the branch does not separately name the environmental condition. Document credential availability in the profile and treat support for a credentialed client as a separate obligation.

## C. One host name serves two purposes

[§4.5.1.2](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.5.1.2) discusses sending server_name when identifying the server by name. [Config.host](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Config.lean#L43-L44) explicitly states both purposes. The [request builder](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/ClientHello.lean#L69-L79) and [reference identifier construction](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/Authentication.lean#L131-L139) both read cfg.host. This is a documented interface choice. RFC 9846 alone does not settle which combinations other identity standards permit.

## D. The mode list has one fixed entry

[§4.3.9](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.3.9) defines the mode vector and a conditional obligation to send it. [makeOffer](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/ClientHello.lean#L74-L79) emits [1, 1]. The first byte gives the vector length and the second gives the mode identifier. [Config](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Config.lean#L34-L56) offers no selector. This fixed serialization policy does not imply that the connection uses session resumption. Name the constant and document the source of the configuration.

## E. The ClientHello omits the certificate authorities list

[§4.3.4](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.3.4) allows a client to send this extension. The outgoing list in [makeOffer](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/ClientHello.lean#L53-L79) omits it. The [incoming request handler](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/Authentication.lean#L48) processes it. Track reception and advertisement separately. The optional feature is unused in this direction. We cannot infer an accidental omission.

## F. Post-handshake client authentication is disabled

Read [§4.3.6](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.3.6) together with [§4.7.2](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.7.2). The [outgoing list](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/ClientHello.lean#L73-L79) does not advertise this capability. The [post-handshake handler](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Client.lean#L65-L74) lists only two other message types. Response obligations conditional on enabling this feature do not establish a missing requirement in this profile. Server obligations are separate.

## G. An empty write emits no application data records in the fragment loop

[§5.1](https://www.rfc-editor.org/rfc/rfc9846.html#section-5.1) permits empty application data records. [writeEx](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Connection.lean#L56-L62) calls [sendApplicationData](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Client.lean#L91-L96), which sends one record per fragment. The [fragment count](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Records/Output.lean#L39-L41) for empty input and a positive limit n is floor((n−1)/n), or zero. This observation covers only application data records emitted by that loop when reached. Other output is out of scope. The RFC permission does not require an empty write to emit an empty record, and this observation does not rule out empty records on other paths.

## Negative control

[§4.7.1](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.7.1) discusses ticket retention. [Messages.lean 21](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages.lean#L21) explicitly states that the client keeps no ticket. Filtering only the two comment patterns would misclassify this as a new finding. Axiom's [technical report](https://axiommath.ai/research/technical-report-openssl/) also describes the fixed configuration, single connection, and memory BIOs.

## Evidence and reproduction limits

The index contains 137 numbered sections and 511 normative keyword occurrences in 445 segments identified by a heuristic. sections.csv includes sections without uppercase normative keywords. clauses.csv numbers occurrences in order. Segment labels provide context. Actor hints and topic links help navigate the source. Ordinary prose, data structures, cross-section conditions, and server obligations still require manual review. [scope.csv](scope.csv) assigns a topic to each occurrence manually. Run `python3 scope.py` to regenerate it. Twenty-one occurrences relate to A–G. The other 490 have topic assignments only. A case label indicates relevance to the discussion and does not certify every clause. The initial labels in clauses.csv cover only A–D and the control. Use scope.csv for the subsequent classification. An absent reference does not establish an omission. A reference does not establish equivalence.

Run `python3 trace.py /path/to/lean-openssl /path/to/rfc9846.txt --show 4.3.8-1` to display local source text and a candidate code location. This run used a line snapshot of the RFC Editor's plain text and modules retrieved from GitHub. All 27 blob hashes were checked. Different formatting may change segmentation or fingerprints. This original index run did not invoke Lean. Behavior outside the model's scope was not classified as a software defect.
