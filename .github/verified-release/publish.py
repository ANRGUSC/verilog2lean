"""Validate the annotated release and its immutable package before publishing."""
from datetime import datetime
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import zipfile
from zoneinfo import ZoneInfo

cfg = json.loads(Path('release-input.json').read_text())
repo, tag, target = (cfg[k] for k in ('repo','tag','target'))
api = 'repos/' + repo + '/'
verilog = repo == 'ANRGUSC/verilog2lean'


def require(ok, why):
    if not ok:
        raise RuntimeError(why)


def gh(*args):
    return subprocess.check_output(['gh', *args], timeout=120)


def read(path, *args):
    return json.loads(gh('api', api + path, *args))


def digest(data):
    return hashlib.sha256(data).hexdigest()


def gates():
    require(os.environ['GITHUB_REPOSITORY'] == repo, 'wrong repository')
    if verilog:
        require(datetime.now(ZoneInfo('America/Los_Angeles')).date().isoformat() == '2026-12-27', 'check release date')
    require(read('commits/main')['sha'] == target, 'main advanced')
    ref = read('git/ref/tags/' + tag)['object']
    require(ref['type'] == 'tag' and ref['sha'] == cfg['oid'], 'wrong tag object')
    obj = read('git/tags/' + ref['sha'])
    require(obj['tag'] == tag and obj['object']['type'] == 'commit' and obj['object']['sha'] == target, 'wrong tagged commit')
    for rid, event, branch, sha, path in cfg['runs']:
        run = read(f'actions/runs/{rid}')
        require((run['id'], run['event'], run['head_branch'], run['head_sha'], run['path'], run['status'],run['conclusion']) ==
                (rid,event,branch,sha,'.github/workflows/'+path,'completed','success'), f'workflow {rid} is not green on the required revision')


def matching():
    return [r for page in read('releases?per_page=100','--paginate','--slurp') for r in page if r['tag_name']==tag]


def check_release(r, draft):
    require(r['tag_name'] == tag and r['name']==cfg['title'] and r['draft'] is draft and not r['prerelease'], 'wrong release')
    if not verilog:
        require(r['body'].encode('utf-8') == notes, 'Cortex release notes must match byte for byte')
    require(r['body'].replace('\r\n','\n').rstrip('\n') == notes.decode().rstrip('\n'), 'different release notes')
    require(len(r['assets'])==len(files) and set(a['name'] for a in r['assets'])==set(files), 'wrong asset set')
    for a in r['assets']:
        data = files[a['name']]
        require(a['state']=='uploaded' and a['size']==len(data) and a.get('digest')=='sha256:'+digest(data), 'asset metadata')
        require(gh('api',api+f"releases/assets/{a['id']}",'-H','Accept: application/octet-stream')==data,'asset content')
    if not draft:
        require(r['published_at'] and r['html_url']=='https://github.com/'+repo+'/releases/tag/'+tag,'publication status')
    return (r['id'], r['updated_at'], sorted(a['id'] for a in r['assets']))


def package():
    artifact = read('actions/artifacts/'+str(cfg['artifact']))
    require(artifact['workflow_run']['id']==cfg['build'] and not artifact['expired']
            and artifact['name']==cfg['artifact_name'], 'artifact provenance')
    z = gh('api',api+f"actions/artifacts/{artifact['id']}/zip")
    require(len(z)==artifact['size_in_bytes'] and 'sha256:'+digest(z)==artifact['digest']==cfg['digest'], 'artifact digest')
    with zipfile.ZipFile(io.BytesIO(z)) as f:
        names = [p for p in f.namelist() if not p.endswith('/')]
        expected = set(cfg['files']) if verilog else {'dist/'+n for n in cfg['files']}|{'notes.md'}
        require(len(names)==len(expected) and set(names)==expected, 'unexpected files')
        result = {n:f.read(n if verilog else 'dist/'+n) for n in cfg['files']}
        for n, contents in result.items():
            require(digest(contents)==cfg['files'][n], 'package changed')
        if verilog:
            path='docs/release-notes/0.1.0.md'
            raw=gh('api',api+'contents/'+path+'?ref='+target,'-H','Accept: application/vnd.github.raw+json')
            body=f'[Release notes at {tag}](https://github.com/{repo}/blob/{tag}/{path})\n\n'.encode()+raw
        else:
            body=f.read('notes.md')
            for doc in ('install','scorecard','cohort'):
                raw=gh('api',api+'contents/docs/'+doc+'.md?ref='+target,'-H','Accept: application/vnd.github.raw+json')
                require(raw and (doc!='cohort' or b'# the call contract' in raw.lower()),'linked documentation')
        require(digest(body)==cfg['notes'], 'unexpected notes')
        return result,body


if __name__ == '__main__':
    gates()
    files, notes = package()
    if verilog:
        require(not matching(), 'release exists')
        for n,b in files.items():
            Path(n).write_bytes(b)
        Path('notes.md').write_bytes(notes)
        gh('release','create',tag,'--repo',repo,'--draft','--verify-tag','--title',cfg['title'],'--notes-file','notes.md',*files)
    draft, = matching()
    first = check_release(draft, True)
    gates()
    fresh, = matching()
    require(check_release(fresh, True)==first, 'draft changed')
    live=read("releases/"+str(first[0]),'--method','PATCH','-F','draft=false')
    for release in (live,read('releases/tags/'+tag)):
        require(check_release(release,False)[0]==first[0],'release id changed')
    print('Published and verified',live['html_url'])
