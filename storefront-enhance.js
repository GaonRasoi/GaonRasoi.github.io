/* HaatLo — 3D Water Bubbles & Liquid Glass (Light Mode only, zero-lag) */
(function(){
  function isLight(){ var t=document.documentElement.getAttribute('data-theme'); return t!=='dark' && t!=='warm'; }
  function reducedMotion(){ try{ return window.matchMedia('(prefers-reduced-motion: reduce)').matches; }catch(e){ return false; } }
  function rand(min,max){ return min + Math.random()*(max-min); }
  var container=null;
  function spawnBubble(){
    var b=document.createElement('span');
    b.className='hl-water-bubble';
    var size=Math.round(rand(14,46));
    var dur=rand(9,18);
    b.style.left=rand(5,92).toFixed(1)+'%';
    b.style.width=size+'px';
    b.style.height=size+'px';
    b.style.setProperty('--dur', dur.toFixed(1)+'s');
    b.style.setProperty('--delay', (-rand(0,dur)).toFixed(1)+'s');
    b.style.setProperty('--sway', Math.round(rand(-28,28))+'px');
    container.appendChild(b);
  }
  function spawnDrops(x,y){
    if(!container) return;
    for(var i=0;i<3;i++){
      var d=document.createElement('span');
      d.className='hl-water-touch';
      var size=Math.round(rand(8,16));
      d.style.left=(x+rand(-14,14))+'px';
      d.style.top=(y+rand(-10,10))+'px';
      d.style.width=size+'px';
      d.style.height=size+'px';
      d.style.setProperty('--tdur', rand(1.4,2.2).toFixed(2)+'s');
      d.style.setProperty('--sway', Math.round(rand(-22,22))+'px');
      container.appendChild(d);
      (function(el){ setTimeout(function(){ if(el.parentNode) el.parentNode.removeChild(el); }, 2600); })(d);
    }
    var drops=container.querySelectorAll('.hl-water-touch');
    if(drops.length>30){ for(var j=0;j<drops.length-30;j++){ drops[j].remove(); } }
  }
  function build(){
    if(container || document.getElementById('hlWaterBubbles')) return;
    if(!isLight() || reducedMotion()) return;
    container=document.createElement('div');
    container.id='hlWaterBubbles';
    document.body.appendChild(container);
    for(var i=0;i<16;i++){ spawnBubble(); }
  }
  function destroy(){
    if(container){ container.remove(); container=null; }
  }
  document.addEventListener('pointerdown', function(e){
    if(!isLight() || !container) return;
    spawnDrops(e.clientX, e.clientY);
  }, { passive:true });
  var scrollTimer=null;
  document.addEventListener('scroll', function(){
    if(!container) return;
    container.classList.add('hl-scrolling');
    if(scrollTimer) clearTimeout(scrollTimer);
    scrollTimer=setTimeout(function(){ if(container) container.classList.remove('hl-scrolling'); }, 160);
  }, { passive:true, capture:true });
  new MutationObserver(function(){
    if(isLight()){ build(); } else { destroy(); }
  }).observe(document.documentElement, { attributes:true, attributeFilter:['data-theme'] });
  if(document.readyState==='loading'){ document.addEventListener('DOMContentLoaded', build); } else { build(); }
})();
