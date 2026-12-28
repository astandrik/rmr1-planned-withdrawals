"""Compile the listed modules, verify literal signatures and replay without Mathlib."""
import os,re,subprocess,tempfile,sys,shutil,hashlib
from pathlib import Path
root=Path(__file__).resolve().parents[1]
named={
 'Exchange':'join toEnd clipped seek findRise up decreases walkUp walk coordinateFixed',
 'Bridge':'flat equivalence fiber singleMove crossing across connected',
 'Envelope':'liftResidual reduce attains bounded endpoints interpolation daily noHoles',
 'Components':'cost obstruction partition',
 'Certificate':'bound merge sharp monotone totals certificate',
 'Priority':'monotone reach noRepeat internal validShift',
 'FirstSmaller':'earliest change nondecreasing higherLong raised blocked pinpoint passing history allShifts',
 'Singleton':'step grows terminal cross noSkip paste noInterior occupied pivotUnique noHigherUnit pivotBound sandwich baseShift slackNeeded localNeeded skipForces localEnough localIff',
 'LastArrow':'latest lastExists triggerAt unique rankBounds localToOrder orderToLocal exactOrders',
 'Hits':'unpack pack faithful anyRow shiftedOrders',
 'Fixed':'reverse decreasing transport sameEdges fixedGraph compiledGraph bound',
 'Orders':'cleanIff commute readyAfter readyBefore separated higherStillEnabled persists obstruction blockedLower belowFixed existsMin tailCut appear firstLow liftLow persistPrefix cutMinimum insertion',
 'Swap':'forcedRank afterCount atRightmostBad noNewAt lowerReady lastDeparture',
 'Normalize':'liftInsert greedySuccess uniqueGreedy toGreedy insertionBound countBound invBound reduces descent swapToGreedy adjacentBound greedyIff',
 'Slack':'weakAfter weakMinimum bringWeak chooseWeak exactToWeak',
 'Decision':'eventEq stateStep prefixTrace bestAt pendingWord pendingAt nextIn bundle fromRelaxation orderExistence',
 'Flat':'rowsOK agree prior instanceOK rootOK checkIff words flatGate isolated separate disconnected',
 'OneEdge':'mustLow transfer one locate singleGraph oneGraph',
 'Sharp':'checkIff audited beyond betweenEnds noMiddle walk slack same good bad sharp',
 'SharpFamily':'reduce expand ends walk compatible grade slack switch success failure needed everyK'}
deps={'Exchange':['Init'],'Bridge':['Exchange'],'Envelope':['Bridge'],'Components':['Exchange'],
      'Certificate':['Init'],'Priority':['Init'],
 'FirstSmaller':['Priority'],
 'Singleton':['FirstSmaller'],
 'LastArrow':['Singleton'],
 'Hits':['LastArrow'],
 'Fixed':['Hits'],
 'Orders':['Priority'],
 'Swap':['Orders'],
 'Normalize':['Swap'],
 'Slack':['FirstSmaller', 'Normalize'],
 'Decision':['Slack'],
 'Flat':['Decision'],
 'OneEdge':['Fixed'],
 'Sharp':['OneEdge'],
 'SharpFamily':['Sharp'],
 'Contracts':['Envelope','Components','Certificate','Priority','Flat','Fixed','SharpFamily']}
namespace={'Swap': 'Orders', 'Normalize': 'Orders', 'Slack': 'Orders', 'Decision': 'Orders'}
inventory=[namespace.get(m,m)+'.'+x for m,ns in named.items()for x in ns.split()]
assert len(inventory)==178
def verify(log):
    records=re.findall(r"'([\w.]+)' (depends on axioms: \[[^\]]*\]|does not depend on any axioms)",log)
    assert [r[0]for r in records]==inventory
    for _,reply in records:
        if '[' in reply:
            assert set(reply.split('[')[1][:-1].replace(' ','').split(','))<={
                'propext','Quot.sound','Classical.choice'}
def main(sdk):
    bin=sdk/'bin'
    with tempfile.TemporaryDirectory()as temp:
        d=Path(temp)
        env={'PATH':str(bin)+os.pathsep+os.environ.get('PATH',''),'LEAN_SYSROOT':str(sdk),
             'LEAN_NUM_THREADS':'1','LEAN_PATH':temp,'HOME':str(d),'LANG':'en_US.UTF-8'}
        def call(*args,should_fail=False):
            p=subprocess.run(args,cwd=d,env=env,capture_output=True,text=True,timeout=360)
            log=p.stdout+p.stderr
            if should_fail:
                if p.returncode==0 or log.lower().count('error:')!=1 or 'type mismatch' not in log.lower():
                    raise ValueError(log)
                assert not re.search(r'PANIC|sorryAx|unknown identifier|warning:',log)
                return log
            if log:print(log.strip(),flush=True)
            assert not p.returncode and not re.search(r'warning:|sorryAx|failed to replay|PANIC|error:',log)
            return log
        assert 'version 4.37.1,' in call(bin/'lean','--version')
        assert Path(call(bin/'lean','--print-prefix').strip()).resolve()==sdk
        for mod,imports in deps.items():
            f=mod+'.lean'
            shutil.copyfile(root/'formal'/f,d/f)
            text=(d/f).read_text()
            assert re.findall(r'^import (.*)$',text,re.M)==imports
            assert not re.search(r'\b(axiom|admit|unsafe|partial|native_decide|sorry|extern|sorryAx)\b',text)
            if mod!='Contracts':assert re.findall(r'^theorem (\w+)',text,re.M)==named[mod].split()
            print(f,hashlib.sha256((d/f).read_bytes()).hexdigest())
            log=call(bin/'lean','-j1','-o',mod+'.olean',f)
        assert re.findall(r'^#print axioms (\S+)',text,re.M)==inventory
        assert len(re.findall(r'^example : ',text,re.M))==len(inventory)
        verify(log)
        for testlog in ['\n'.join(log.splitlines()[1:]),log.replace('Exchange.join','Dummy.join'),
                        log.replace('Exchange.toEnd','Exchange.join')]:
            try:verify(testlog)
            except AssertionError:pass
            else:raise RuntimeError('incomplete audit accepted')
        # A separate query records the entire public signature including initial binders.
        (d/'Signatures.lean').write_text('import Contracts\n'+''.join('#check @'+s+'\n' for s in inventory))
        out=call(bin/'lean','-j1','Signatures.lean')
        assert re.findall(r'^@?(\w+\.\w+) : ',out,re.M)==inventory
        # Strengthen a requested conclusion, and independently simulate a declaration
        # which has acquired an extra hypothesis. Both imports must fail on type.
        for idx,(old,new) in enumerate([('2322','2323'),
                              ('@Certificate.totals','(fun (_ : False) ↦ @Certificate.totals)'),
                              ('@Fixed.compiledGraph','(@id (False → _) (fun _ ↦ @Fixed.compiledGraph))'),
                              ('@Orders.orderExistence','(@id (False → _) (fun _ ↦ @Orders.orderExistence))'),
                              ('@Orders.adjacentBound','(@id (False → _) (fun _ ↦ @Orders.adjacentBound))'),
                              ('@OneEdge.oneGraph','(@id (False → _) (fun _ ↦ @OneEdge.oneGraph))'),
                              ('@SharpFamily.everyK','(@id (False → _) (fun _ ↦ @SharpFamily.everyK))')],1):
            assert text.count(old)==1
            f='Mismatch'+str(idx)+'.lean'
            (d/f).write_text(text.replace(old,new))
            mismatch=call(bin/'lean','-j1',f,should_fail=True)
            line=text[:text.index(old)].count('\n')+1
            at=int(re.search(re.escape(f)+r':(\d+):\d+: error:',mismatch)[1])
            assert line<=at<=line+3 and ('2323' if idx==1 else 'False') in mismatch,(at,line,mismatch[-700:])
            print('EXPECTED TYPE REJECTION',idx,'line',at)
        assert 'replaying Contracts with --fresh' in call(bin/'leanchecker','--fresh','--verbose','Contracts')
        print('PASS 178 imported types, theorem inventory, axiom checks and fresh kernel replay')
if __name__=='__main__':
    if not __debug__ or len(sys.argv)!=2:raise SystemExit('Supply path to Lean 4.37.1. No -O mode.')
    main(Path(sys.argv[1]).resolve(strict=True))
