"""Run from the experiment directory: python3 -m unittest discover -s tests"""
import csv
import unittest

from refine import aggregate, candidates, discover, equivalence, rfc
from refine.common import DATA, LEAN, RESULTS, read_json
from refine.domains import DOMAINS

EMPTY = "def S (x : CcsReceive) : Bool := x.reaction == .drops"
SAME = "def h (r : CcsReceive.Reaction) : Bool := match r with | .drops => true | _ => false\ndef S (x : CcsReceive) : Bool := h x.reaction"
OTHER = "def S (x : CcsReceive) : Bool := x.reaction != .drops"


class Citations(unittest.TestCase):
    def test_real_quote_accepted_and_fakes_rejected(self):
        real = "Clients MUST NOT offer multiple KeyShareEntry values for the same group"
        self.assertTrue(rfc.quote_in(real, ["4.3.8"]))
        self.assertFalse(rfc.quote_in(real.replace("MUST NOT", "MAY"), ["4.3.8"]))
        self.assertFalse(rfc.quote_in(real, ["4.3.3"]))

    def test_every_stored_requirement_quote_occurs_in_its_section(self):
        reqs = read_json(RESULTS / "requirements.json")
        self.assertGreater(len(reqs), 1000)
        self.assertEqual([r["id"] for r in reqs if not rfc.quote_in(r["quote"], [r["section"]])], [])

    def test_every_section_is_in_the_ledger(self):
        with (RESULTS / "coverage_ledger.csv").open(encoding="utf8") as fp:
            rows = list(csv.reader(fp))[1:]
        self.assertEqual(len(rows), 137)


class Blinding(unittest.TestCase):
    def test_comments_are_removed(self):
        code, notes = discover.split_comments(["def a := 1 -- OpenSSL deviates from RFC 9846", "/-- x /- y -/ z", "w -/ def b := 2"])
        self.assertEqual([c.strip() for c in code], ["def a := 1", "", "def b := 2"])
        self.assertIn("deviates", notes[1])

    def test_annotations_are_all_labels(self):
        self.assertEqual(sum(len(discover.notes_of(m)) for m in discover.modules()), 67)

    def test_blinded_code_contains_no_annotation(self):
        for m in discover.modules():
            code = "\n".join(discover.split_comments(discover.source(m))[0])
            self.assertNotRegex(code, "Unspecified in|OpenSSL deviates")

    def test_generation_prompts_show_neither_reference_nor_model(self):
        for name in DOMAINS:
            text = candidates.prompt(name, "direct")
            for word in ("Axiom", "OpenSSL", "Reference.", "Bridge", "unresolved x"):
                self.assertNotIn(word, text)


class Checking(unittest.TestCase):
    def test_unsafe_code_is_refused(self):
        for bad in ("#eval 1", "import Lean", "axiom a : False", "def S := sorry", "unsafe def S := 1"):
            self.assertEqual(candidates.compile_one("CcsReceive", bad)["error"], "forbidden construct")

    def test_equivalence_is_proved_and_difference_witnessed(self):
        codes = [EMPTY, SAME, OTHER]
        vectors = [candidates.compile_one("CcsReceive", c)["vector"] for c in codes]
        groups, records, _ = equivalence.clusters("CcsReceive", codes, vectors)
        self.assertEqual(groups, [[0, 1], [2]])
        self.assertEqual({r["status"] for r in records}, {"equivalent", "inequivalent"})

    def test_a_false_equivalence_claim_is_unknown(self):
        # Equal vectors are claimed for different predicates: Lean must refuse, and the result must not merge them.
        n = len(read_json(RESULTS / "semantic_tables.json")["CcsReceive"]["reference"])
        groups, records, _ = equivalence.clusters("CcsReceive", [EMPTY, OTHER], ["0" * n, "0" * n])
        self.assertEqual(records[0]["status"], "unknown")
        self.assertEqual(groups, [[0], [1]])

    def test_agreement_on_a_sample_is_not_equivalence(self):
        a = "def S (x : ProtectedRecord) : Bool := x.contentLength == 0"
        b = "def S (x : ProtectedRecord) : Bool := x.contentLength == 0 || x.contentLength == 123456789"
        vectors = [candidates.compile_one("ProtectedRecord", c)["vector"] for c in (a, b)]
        self.assertEqual(vectors[0], vectors[1])
        self.assertEqual(equivalence.clusters("ProtectedRecord", [a, b], vectors)[1][0]["status"], "unknown")

    def test_majority(self):
        self.assertEqual(aggregate.majority(["110", "100", "101"]), "100")
        self.assertEqual(aggregate.majority(["10", "01"]), "00")  # a tie does not accept


class Results(unittest.TestCase):
    def test_findings_are_verified_and_cited(self):
        rows = read_json(RESULTS / "findings.json")
        self.assertFalse([r["id"] for r in rows if r["verification"].startswith("FAILED")])
        for r in rows:
            self.assertTrue(rfc.quote_in(r["rfc_clause"], [r["rfc_section"]]), r["id"])

    def test_refinement_preserves_the_pinned_client(self):
        r = read_json(RESULTS / "refinement.json")
        self.assertEqual((r["build_exit"], r["failed_modules"], r["differential_equal"]), (0, [], True))
        self.assertTrue(r["theorems_unedited"] and r["refined_theorems_and_checks_ok"])

    def test_human_sheet_is_unfilled_and_complete(self):
        with (DATA / "human_review.csv").open(encoding="utf8") as fp:
            rows = list(csv.DictReader(fp))
        self.assertEqual(len(rows), sum(map(len, read_json(RESULTS / "reference_review.json").values())))

    def test_no_lean_file_uses_sorry(self):
        for path in list(LEAN.glob("*.lean")) + list((LEAN / "refined").glob("*.lean")):
            self.assertNotRegex(path.read_text(), r"\bsorry\b|native_decide")


if __name__ == "__main__":
    unittest.main()
