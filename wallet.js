/* Flux wallet: Gmail OTP (Brevo) & Google sign-in, user profile, UPI verification, and automated pool withdrawals. */
(function () {
  var C = window.FLUX_FIREBASE, RATE = 100000;
  var W = window.Wallet = {
    ok: false,
    ready: false,
    user: null,
    profile: null,
    points: 0,
    withdrawn: 0,
    best: {},
    poolBalance: 0,
    autoPayout: true,
    razorpayConfigured: false,
    withdrawals: [],
    lastError: '',
    onChange: function () {}
  };

  var auth = null, db = null, FV = null;
  var hasFb = !!(C && C.apiKey && window.firebase);
  if (hasFb) {
    if (!firebase.apps.length) firebase.initializeApp(C);
    try { if (firebase.analytics) firebase.analytics(); } catch (e) {}
    auth = firebase.auth();
    db = firebase.firestore();
    FV = firebase.firestore.FieldValue;
  }
  W.ok = true;

  function reset() {
    W.user = null;
    W.profile = null;
    W.points = 0;
    W.withdrawn = 0;
    W.best = {};
    W.withdrawals = [];
  }

  function apiFetch(url, opts) {
    opts = opts || {};
    var headers = Object.assign({ 'X-Requested-With': 'XMLHttpRequest' }, opts.headers || {});
    if (opts.body && !headers['Content-Type']) headers['Content-Type'] = 'application/json';
    return fetch(url, Object.assign({}, opts, { headers: headers, credentials: 'include' }))
      .then(function (r) {
        return r.json().catch(function () { return {}; }).then(function (d) {
          if (!r.ok) throw new Error(d.error || ('Request failed (' + r.status + ')'));
          return d;
        });
      });
  }

  function refreshPoolStatus() {
    return apiFetch('/api/pool/status').then(function (d) {
      if (d && typeof d.poolBalance === 'number') {
        W.poolBalance = d.poolBalance;
        W.autoPayout = Boolean(d.autoPayout);
        W.razorpayConfigured = Boolean(d.razorpayConfigured);
      }
    }).catch(function () {});
  }

  function loadOtpWallet(email) {
    W.user = { uid: 'otp:' + email, email: email, isOtp: true };
    return apiFetch('/api/wallet/me').then(function (d) {
      if (!W.user || !W.user.isOtp || W.user.email !== email) return;
      W.profile = d.profile || { email: email, displayName: email.split('@')[0], verifiedUpi: '' };
      W.points = d.points || 0;
      W.withdrawn = d.withdrawn || 0;
      W.best = d.best || {};
      W.poolBalance = d.poolBalance || 0;
      W.autoPayout = Boolean(d.autoPayout);
      W.razorpayConfigured = Boolean(d.razorpayConfigured);
      W.withdrawals = Array.isArray(d.withdrawals) ? d.withdrawals : [];
      W.ready = true;
      W.onChange();
    }).catch(function () {
      W.ready = true;
      W.onChange();
    });
  }

  function checkOtpSession() {
    return Promise.all([apiFetch('/api/auth/me').catch(function () { return null; }), refreshPoolStatus()]).then(function (res) {
      var d = res[0];
      if (d && d.authenticated && d.email) {
        return loadOtpWallet(d.email);
      }
      reset();
      W.ready = true;
      W.onChange();
    });
  }

  function handleFirebase(u) {
    if (u && !u.isAnonymous) {
      W.ready = true;
      W.user = u;
      W.profile = { email: u.email || '', displayName: u.displayName || (u.email || 'Player').split('@')[0], verifiedUpi: '' };
      var ref = db.doc('users/' + u.uid);
      Promise.all([
        ref.get().then(function (s) {
          if (s.exists) return s;
          return ref.set({ points: 0, withdrawn: 0, best: {} }).then(function () { return ref.get(); });
        }),
        refreshPoolStatus()
      ]).then(function (res) {
        var s = res[0];
        if (!W.user || W.user.uid !== u.uid) return;
        var d = s.data() || {};
        W.points = d.points || 0;
        W.withdrawn = d.withdrawn || 0;
        W.best = d.best || {};
        W.onChange();
      }).catch(function (e) { console.error(e); });
      return;
    }
    checkOtpSession();
  }

  if (auth) {
    auth.onAuthStateChanged(handleFirebase);
  } else {
    checkOtpSession();
  }

  W.refresh = function () {
    if (W.user && W.user.isOtp) return loadOtpWallet(W.user.email);
    return refreshPoolStatus().then(function () { W.onChange(); });
  };

  W.sendOtp = function (email) {
    return apiFetch('/api/auth/send-otp', {
      method: 'POST',
      body: JSON.stringify({ email: (email || '').trim() })
    });
  };

  W.verifyOtp = function (email, otp) {
    return apiFetch('/api/auth/verify-otp', {
      method: 'POST',
      body: JSON.stringify({ email: (email || '').trim(), otp: (otp || '').trim() })
    }).then(function (d) {
      return loadOtpWallet(d.user.email).then(function () { return d; });
    });
  };

  W.updateProfile = function (displayName) {
    if (!W.user || !W.user.isOtp) return Promise.reject(new Error('Sign in with Gmail OTP to customize your profile.'));
    return apiFetch('/api/user/profile', {
      method: 'POST',
      body: JSON.stringify({ displayName: (displayName || '').trim() })
    }).then(function (d) {
      W.profile = d.profile;
      W.onChange();
      return d.profile;
    });
  };

  W.verifyUpi = function (upi) {
    upi = (upi || '').trim().toLowerCase();
    if (!/^[\w.\-]{2,}@[a-zA-Z]{2,}$/.test(upi)) {
      return Promise.reject(new Error('Enter a valid UPI ID like name@okaxis'));
    }
    if (W.user && W.user.isOtp) {
      return apiFetch('/api/wallet/verify-upi', {
        method: 'POST',
        body: JSON.stringify({ upi: upi })
      }).then(function (d) {
        W.profile = d.profile;
        W.onChange();
        return d;
      });
    }
    W.profile = Object.assign({}, W.profile || {}, { verifiedUpi: upi, verificationMode: 'vpa-format' });
    W.onChange();
    return Promise.resolve({ ok: true, profile: W.profile, message: 'UPI format verified for ' + upi + '.' });
  };

  W.signIn = function () {
    if (!auth) return Promise.reject(new Error('Google Sign-In unavailable'));
    var p = new firebase.auth.GoogleAuthProvider(), cu = auth.currentUser;
    p.setCustomParameters({ prompt: 'select_account' });
    var go = (cu && cu.isAnonymous)
      ? cu.linkWithPopup(p).catch(function (e) {
          if (e.code === 'auth/credential-already-in-use' || e.code === 'auth/email-already-in-use') return auth.signInWithPopup(p);
          throw e;
        })
      : auth.signInWithPopup(p);
    return go.then(function () { return auth.currentUser.getIdToken(true); }).then(function () { handleFirebase(auth.currentUser); });
  };

  W.signOut = function () {
    var tasks = [apiFetch('/api/auth/logout', { method: 'POST' }).catch(function () {})];
    if (auth && auth.currentUser) tasks.push(auth.signOut().catch(function () {}));
    return Promise.all(tasks).then(function () {
      reset();
      W.ready = true;
      W.onChange();
    });
  };

  W.add = function (gain, best) {
    W.points += gain;
    W.best = best;
    if (W.user && W.user.isOtp) {
      return apiFetch('/api/wallet/add', {
        method: 'POST',
        body: JSON.stringify({ gain: gain, best: best })
      }).then(function (d) {
        W.points = d.points;
        W.withdrawn = d.withdrawn;
        W.best = d.best;
        W.poolBalance = d.poolBalance;
        W.lastError = '';
        W.onChange();
      }).catch(function (e) {
        W.lastError = e.message;
        console.error(e);
      });
    }
    return db.doc('users/' + W.user.uid).update({ points: FV.increment(gain), best: best, last: FV.serverTimestamp() })
      .then(function () { W.lastError = ''; W.onChange(); })
      .catch(function (e) { W.lastError = e.code || e.message; console.error(e); });
  };

  W.withdraw = function (upi) {
    upi = (upi || '').trim().toLowerCase();
    if (!/^[\w.\-]{2,}@[a-zA-Z]{2,}$/.test(upi)) {
      return Promise.reject(new Error('Enter a valid UPI ID like name@okaxis'));
    }
    if (W.user && W.user.isOtp) {
      return apiFetch('/api/wallet/withdraw', {
        method: 'POST',
        body: JSON.stringify({ upi: upi })
      }).then(function (d) {
        W.withdrawn = d.withdrawn;
        W.poolBalance = d.poolBalance;
        if (d.record) W.withdrawals = [d.record].concat(W.withdrawals || []);
        W.onChange();
        return d.message;
      });
    }
    var ref = db.doc('users/' + W.user.uid);
    return ref.get().then(function (s) {
      var d = s.data() || {}, sp = d.points || 0, sw = d.withdrawn || 0, shown = W.points;
      W.points = sp; W.withdrawn = sw;
      var avail = sp - sw, rs = Math.floor(avail / RATE);
      if (sp < shown) throw new Error('Only ' + sp.toLocaleString() + ' of your ' + shown.toLocaleString() + ' points were saved on the server (' + (W.lastError || 'save failed') + '). Check the Firestore rules.');
      if (rs < 1) throw new Error('You need 1,00,000 points for ₹1. You have ' + avail.toLocaleString() + '.');
      var pts = rs * RATE, b = db.batch();
      b.set(db.collection('withdrawals').doc(), { uid: W.user.uid, upi: upi, points: pts, rupees: rs, status: 'pending', ts: FV.serverTimestamp() });
      b.update(ref, { withdrawn: FV.increment(pts) });
      return b.commit().then(function () {
        W.withdrawn += pts;
        W.onChange();
        return 'Request sent: ₹' + rs + ' to ' + upi + '. Admin will pay it and mark it done.';
      });
    });
  };
})();
