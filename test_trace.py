"""Run after trace.py. Tests check the evidence ledger, not TLS."""
import csv, json, unittest
from pathlib import Path
def rows(name):
    with open(name+'.csv',encoding='utf8') as f:
        return list(csv.reader(f))[1:]
class Ledger(unittest.TestCase):
    def test_counts(self):
        a=rows('sections'); b=rows('clauses')
        self.assertEqual(len(a),137)
        self.assertEqual(len(b),511)
        self.assertEqual(len(set(x[0] for x in b)),511)
        self.assertEqual(len(set((x[1],x[2]) for x in b)),445)
        for k,_,n,_ in a:self.assertEqual(sum(x[1]==k for x in b),int(n))
    def test_evidence(self):
        b={x[0]:x[-1] for x in rows('clauses')}
        for k,v in [('4.3.8-1','A'),('4.5.1-3','B'),('4.5.1.2-8','C'),('4.3.9-2','D'),('4.7.1-14','Control')]:
            self.assertEqual(b[k],v)
    def test_files(self):
        src=json.loads(Path('blobs.json').read_text())
        self.assertEqual(len(src),27)
        for x in rows('clauses'):
            if x[7].startswith('https'):
                self.assertIn('spec/tls/'+x[7].split('/spec/tls/')[1].split('#')[0],src)
if __name__=='__main__': unittest.main()
