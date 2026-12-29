"""RFC 9846 → pinned Lean source navigation and manually reviewed evidence."""
from pathlib import Path
import csv, re, hashlib, sys, json
REV='a539d749c64cc7b23d894fa443c4c766e073c321'
URL='https://github.com/AxiomMath/lean-openssl/blob/'+REV+'/spec/tls/'
def write(name,head,rows):
    with open(name+'.csv','w',encoding='utf8',newline='') as fp:
        w=csv.writer(fp,lineterminator='\n')
        w.writerow(head.split('|'));w.writerows(rows)
def inputs():
    if len(sys.argv)==2:
        d=json.loads(Path(sys.argv[1]).read_text())
        return d['rfc'],d['files']
    if len(sys.argv)!=3:sys.exit('trace.py CHECKOUT RFC9846.txt')
    base=Path(sys.argv[1]); f={}; todo=['spec/Spec.lean']
    while todo:
        p=todo.pop()
        if p in f:continue
        f[p]=(base/p).read_text()
        todo.extend('spec/'+x.replace('.','/')+'.lean' for x in re.findall(r'import (?:all )?(tls\.[\w.]+)',f[p]))
    return Path(sys.argv[2]).read_text(encoding='utf-8-sig').splitlines(),f
def blob(s):
    b=s.encode()
    return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def parse(r):
    result={}; key=None
    for line in r:
        if line.strip()=='Contributors' and key=='F.10':break
        m=re.match(r'^(?:Appendix )?((?:\d+|[A-F])(?:\.\d+)*)\.\s{2,}',line)
        if m:
            key=m[1]
            if key in result:raise ValueError(key)
            result[key]=[]
        elif key:result[key].append(line)
    assert len(result)==137
    return result
def anchor(k):
    return 'https://www.rfc-editor.org/rfc/rfc9846.html#'+('appendix-' if k[0].isalpha() else 'section-')+k
# Chapter routing only. Rules below override it for individual sentences.
route={'1':'Background','2':'Client:25','2.2':'Messages:22','2.3':'Early data','3':'Wire/Presentation:1','4':'Client:25',
'4.1':'KeySchedule:129','4.2':'Messages/KeyExchange:29','4.2.2':'Messages/ClientHello:60','4.2.3':'Messages/KeyExchange:73','4.2.4':'Messages/KeyExchange:60','4.3':'Messages/Extensions:110','4.3.1':'Messages/HelloChecks:164','4.3.2':'Messages/HelloChecks:122','4.3.3':'Config:50','4.3.4':'Messages/Authentication:37','4.3.5':'Messages/Authentication:37','4.3.6':'Client:66','4.3.7':'Config:46','4.3.8':'Config:48','4.3.8.1':'Group parameters','4.3.8.2':'Group parameters','4.3.9':'Messages/ClientHello:77','4.3.10':'Early data','4.3.11':'Session resumption',
'4.4':'Client:39','4.4.1':'Messages/Authentication:28','4.4.2':'Messages/Authentication:37','4.5':'Messages/Authentication:129','4.5.1':'Messages/Authentication:93','4.5.1.2':'CertificatePolicy:123','4.5.2':'Messages/Authentication:179','4.5.3':'Messages/Authentication:195','4.6':'Early data','4.7':'Client:66','4.7.1':'Messages:22','4.7.2':'Client:66','4.7.3':'Messages:31',
'5':'Records/Input:33','5.1':'Records/Output:39','5.2':'Records/Protection:169','5.3':'Records/Protection:111','5.4':'Records/Protection:125','5.5':'Record layer scope','6':'Alerts:28','6.1':'Connection:64','7':'KeySchedule:1','7.5':'Exporters','8':'Server replay handling','9':'Config:34','9.2':'Messages/ClientHello:60','9.3':'Version compatibility','10':'Security context','11':'Registry management','12':'References','A':'Client:25','A.2':'Server state machine','B':'Wire:1','B.1':'Records/Protection:43','B.2':'Alerts:28','B.4':'KeySchedule:89','C':'Implementation notes','C.1':'Random:1','C.2':'CertificatePolicy:123','D':'Legacy version scope','E':'Compatibility','E.4':'Client:56','F':'Property overview'}
rules=[('server_name','Messages/ClientHello:79'),('client_shares','Config:48'),('no suitable certificate','Client:54'),('close_notify','Connection:64'),('NewSessionTicket','Messages:22'),('HelloRetryRequest','Messages/KeyExchange:60'),('padding','Records/Protection:125'),('legacy_session_id','Messages/ClientHello:117'),('supported_versions','Messages/HelloChecks:164'),('CertificateRequest','Messages/Authentication:37'),('KeyUpdate','Messages:31')]
def target(k):
    while k not in route:k=k.rsplit('.',1)[0]
    return route[k]
def link(ref):
    if ':' not in ref:return ref
    path,num=ref.split(':')
    return URL+path+'.lean#L'+num
norm=re.compile(r'\b(?:MUST(?: NOT)?|SHALL(?: NOT)?|SHOULD(?: NOT)?|MAY|REQUIRED|(?:NOT )?RECOMMENDED|OPTIONAL)\b')
def run():
    pick=None
    if '--show' in sys.argv:
        ix=sys.argv.index('--show'); pick=sys.argv[ix+1]; del sys.argv[ix:ix+2]
    r,f=inputs(); sec=parse(r)
    hashes={p:blob(s) for p,s in f.items()}
    assert hashes==json.loads(Path('blobs.json').read_text()),'Unexpected Lean source'
    for q in list(route.values())+[x[1] for x in rules]:
        if ':' in q:
            p,i=q.split(':');assert int(i)<=len(f['spec/tls/'+p+'.lean'].splitlines())
    excluded=sum(bool(re.search(r'-- (Unspecified in|OpenSSL deviates from) RFC 9846\b',l)) for s in f.values() for l in s.splitlines())
    assert excluded==67
    idx=[];rows=[]
    for k,lines in sec.items():
        s=' '.join(' '.join(lines).split())
        sentences=re.split(r'(?<=[.!?])\s+(?=[A-Z0-9*"(\[])',s)
        count=0
        for j,sentence in enumerate(sentences,1):
            tags=[v for v in ('client','server','implementations','application','sender','receiver','peer') if re.search(r'\b'+v+r's?\b',sentence,re.I)]
            kw=list(norm.finditer(sentence))
            if not kw:continue
            marks=[]
            if k in ('4.3.8','9.2') and re.search('empty client_shares|list MAY be empty|empty KeyShare.client_shares',sentence):marks.append('A')
            if k=='4.5.1' and 'no suitable certificate' in sentence:marks.append('B')
            if k=='4.5.1.2' and 'server_name' in sentence:marks.append('C')
            if k=='4.3.9' and 'psk_key_exchange_modes' in sentence and 'client MUST provide' in sentence:marks.append('D')
            if k=='4.7.1' and 'delete tickets earlier' in sentence:marks.append('Control')
            ref=next((v for t,v in rules if t.lower() in sentence.lower()),target(k))
            if 'B' in marks:ref='Client:54'
            if 'A' in marks:ref='Config:48'
            for m in kw:
                count+=1
                if pick==k+'-'+str(count):
                    print(sentence,link(ref),sep='\n')
                    if ':' in ref:
                        q,num=ref.split(':')
                        print('\n'.join(f['spec/tls/'+q+'.lean'].splitlines()[max(0,int(num)-3):int(num)+4]))
                rows.append([k+'-'+str(count),k,j,m[0],','.join(tags),hashlib.sha256(sentence.encode()).hexdigest()[:16],anchor(k),link(ref),'+'.join(marks) or 'Unreviewed'])
        idx.append([k,anchor(k),count,link(target(k))])
    write('sections','Section|RFC|Keyword count|Topic or source location',idx)
    write('clauses','ID|Section|Segment number|Normative keyword|Actor hints|Segment fingerprint|Source|Candidate location or topic|Segment review',rows)
    print(len(idx),len(rows),len(set((x[1],x[2]) for x in rows)),[x[0] for x in rows if x[-1]!='Unreviewed'])
if __name__=='__main__':run()
